# frozen_string_literal: true

module MiniLean
  module Inductive
    # 全型の motive、全コンストラクタの分岐、最後に対象の添字と値を並べる。
    private

    # motive の値域を表す宇宙変数は、宣言側のどの名前とも重ねない。
    def fresh_output_level(levels)
      candidate = :u
      index = 1
      while levels.include?(candidate)
        candidate = :"u_#{index}"
        index += 1
      end
      candidate
    end

    def install_recursors(group, params, levels)
      # 相互帰納型が Prop になり得るときは、各型が空または単一分岐でも
      # データへの除去を許さない。全メンバーの結果宇宙は検査済みで等しい。
      restricted = if group.one?
                     small_elimination?(group.first, params)
                   else
                     !Levels.leq?(1, group.first.level)
                   end
      output = restricted ? 0 : fresh_output_level(levels)
      rec_levels = restricted ? levels : [output, *levels]
      arguments = params.map(&:first)
      motives = group.to_h { |family| [family.name, family.motive] }
      prefix = params.dup
      group.each do |family|
        subject = family_term(family, levels, arguments)
        prefix << [family.motive, close(family.indices, pi(subject, sort(output)))]
      end
      branches = {}
      group.each do |family|
        family.cases.each do |branch|
          branches[family.name] ||= {}
          branches[family.name][branch.name] = [prefix.size, branch]
          prefix << [local, branch_type(branch, family, levels, arguments, motives)]
        end
      end
      group.each do |family|
        name = recursor_name(family)
        major = local
        inputs = prefix + family.indices + [[major, family_term(family, levels, arguments)]]
        result = app(family.motive, *family.indices.map(&:first), major)
        polymorphic(name, rec_levels, close(inputs, result))
        branch = family.cases.first
        k_rule = group.one? && family.cases.one? && branch.fields.empty? && Levels.equal?(family.level, 0)
        cases = branches.fetch(family.name, {})
        @recursors[name] = [params.size, prefix.size, inputs.size, cases, k_rule]
        if group.one? && family.indices.empty? && family.cases.one? && branch.calls.empty?
          @records[family.name] = [params.size, branch.name, branch.fields.size]
        end
      end
    end

    def family_term(family, levels, params)
      return app(family.specialization, *family.indices.map(&:first)) if family.specialization
      app(const(family.name, *levels), *params, *family.indices.map(&:first))
    end

    def branch_type(branch, family, levels, params, motives)
      xs = branch.fields.map(&:first)
      constructor = branch.constructor || app(const(branch.name, *levels), *params)
      value = app(constructor, *xs)
      hypotheses = branch.calls.map do |call|
        child = app(xs.fetch(call.position), *call.arguments.map(&:first))
        goal = app(motives.fetch(call.target.name), *call.indices, child)
        [local, close(call.arguments, goal)]
      end
      close(branch.fields + hypotheses, app(family.motive, *branch.indices, value))
    end

    def reduce_recursor(head, args, ctx)
      count, prefix, arity, branches, k_rule = @recursors.fetch(head[1])
      return unless args.size == arity
      # K：引数のない唯一のコンストラクタで、添字も一致する場合。
      if k_rule
        ctor = const(branches.keys.first, *head[2].drop(1))
        result = lookup(ctor)
        args.take(count).each { |x| result = substitute(result[2], x) }
        expected = spine(result).last.drop(count)
        actual = args[prefix...-1]
        return args[prefix - 1] if expected.zip(actual).all? { |x, y| equal_terms?(x, y, ctx) }
      end
      subject = whnf(args.last, ctx)
      subject = expand_string(subject.last) if subject.first == "str"
      ctor, all_fields = spine(subject)
      # 構造体の変数 x も mk x.1 … x.n と等しい。Prop の射影には
      # 制約があるので、データ型のときだけこの規則を使う。
      record = head[1].delete_suffix(".rec")
      if @records.key?(record) && !(ctor.first == "const" && branches.key?(ctor[1]))
        position, branch = branches.values.first
        unless Levels.equal?(universe(infer(args.last, ctx), ctx), 0)
          projections = branch.fields.each_index.map { |i| proj(record, i, args.last) }
          return app(args.fetch(position), *projections)
        end
      end
      return unless ctor.first == "const" && branches.key?(ctor[1])
      position, branch = branches.fetch(ctor[1])
      count = branch.skip || count
      fields = all_fields.drop(count)
      hypotheses = branch.calls.map do |call|
        # 実際のコンストラクタ型から添字を読み直す。先行フィールドを順に代入。
        type = lookup(ctor)
        all_fields.take(count + call.position).each { |arg| type = substitute(type[2], arg) }
        inputs, result = telescope(type[1]) { |part| whnf(part, ctx) }
        indices = spine(result).last.last(call.indices.size)
        child = app(fields.fetch(call.position), *inputs.map(&:first))
        rec = const(recursor_name(call.target), *head[2])
        body = app(rec, *args.take(prefix), *indices, child)
        close_open(inputs, body)
      end
      app(args.fetch(position), *fields, *hypotheses)
    end

    # 周囲の自由変数を λ の本数だけずらしてから局所変数を閉じる。
    def close_open(inputs, body)
      inputs.reverse_each do |x, type|
        body = lam(type, abstract_local(shift(body, 1), x))
      end
      body
    end

    def projection_type(name, index, value, ctx)
      head, params = spine(whnf(infer(value, ctx), ctx))
      _, ctor, size = @records.fetch(name) { reject(:invalidProj, "not a record", name: name, index: index, term: value) }
      unless head.first == "const" && head[1] == name && index.is_a?(Integer) && index.between?(0, size - 1)
        reject(:invalidProj, "invalid projection", name: name, index: index, term: value)
      end
      type = lookup(const(ctor, *head[2]))
      params.each { |arg| type = substitute(type[2], arg) }
      index.times { |i| type = substitute(type[2], proj(name, i, value)) }
      field = type[1]
      if Levels.equal?(universe(infer(value, ctx), ctx), 0) && !Levels.equal?(universe(field, ctx), 0)
        reject(:invalidProj, "data projection from Prop", name: name, index: index, term: value)
      end
      field
    end

    def reduce_projection(name, index, value, ctx)
      count, ctor, = @records.fetch(name)
      subject = whnf(value, ctx)
      subject = expand_string(subject.last) if subject.first == "str"
      head, args = spine(subject)
      return args.fetch(count + index) if head.first == "const" && head[1] == ctor
      nil
    end
  end
end
