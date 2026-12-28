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

    def install_recursors(group, params, levels, recursive)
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
      group.each_with_index do |family, index|
        subject = family_term(family, levels, arguments)
        label = group.one? ? "motive" : "motive_#{index + 1}"
        motive_type = close(family.indices, pi(subject, sort(output), name: "t"))
        prefix << [family.motive, motive_type, label]
      end
      branches = {}
      group.each do |family|
        family.cases.each do |branch|
          branches[family.name] ||= {}
          branches[family.name][branch.name] = [prefix.size, branch]
          parent = family.specialization ? spine(family.specialization).first[1] : family.name
          label = branch.name.delete_prefix("#{parent}.")
          prefix << [local, branch_type(branch, family, levels, arguments, motives), label]
        end
      end
      group.each do |family|
        name = recursor_name(family)
        major = local
        inputs = prefix + family.indices + [[major, family_term(family, levels, arguments), "t"]]
        result = app(family.motive, *family.indices.map(&:first), major)
        polymorphic(name, rec_levels, close(infer_implicit_inputs(inputs), result))
        branch = family.cases.first
        k_rule = group.one? && family.cases.one? && branch.fields.empty? && Levels.equal?(family.level, 0)
        cases = branches.fetch(family.name, {})
        rules = cases.to_h do |ctor, (position, alternative)|
          rhs = rule_body(prefix, position, alternative, rec_levels)
          [ctor, { constructor: ctor, fields: alternative.fields.size, rhs: rhs }]
        end
        @recursors[name] = [params.size, prefix.size, inputs.size, cases, k_rule, rules]
        # 単一コンストラクタなら射影できる。η 展開にはさらに条件がある。
        next if family.specialization || !family.cases.one?

        shape = [params.size, branch.name, branch.fields.size]
        @projections[family.name] = [*shape, family.indices.size]
        @records[family.name] = shape if family.indices.empty? && !recursive
      end
    end

    # 後続の明示引数の型から分かる変数を、右から左へ集める。
    # 結果の型だけに現れる変数は暗黙にしない。計算規則には元の指定を使う。
    def infer_implicit_inputs(inputs)
      needed = {}
      inputs.reverse_each.map do |x, domain, name, info|
        explicit = info.nil? || info == "default"
        collect_dependencies(domain, needed) if explicit || needed[x]
        info = "implicit" if explicit && needed[x]
        [x, domain, name, info]
      end.reverse
    end

    def collect_dependencies(domain, needed)
      stack = [domain]
      seen = {}.compare_by_identity
      until stack.empty?
        node = stack.pop
        next unless node.is_a?(Array) && !seen[node]
        seen[node] = true
        if node.first == "local"
          needed[node] = true
        else
          stack.concat(node)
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
        field_name = branch.fields.fetch(call.position)[2] || "_"
        # Lean のマクロが付けたスコープは名前の末尾に残す。
        base, marker, scope = field_name.partition("._@.")
        [local, close(call.arguments, goal), "#{base}_ih#{marker}#{scope}"]
      end
      close(branch.fields + hypotheses, app(family.motive, *branch.indices, value))
    end

    # 各分岐を選ぶ計算規則を宣言時に λ 式として作る。
    def rule_body(prefix, position, branch, levels)
      shared = prefix.map(&:first)
      fields = branch.fields.map(&:first)
      hypotheses = branch.calls.map do |call|
        child = app(fields.fetch(call.position), *call.arguments.map(&:first))
        rec = const(recursor_name(call.target), *levels)
        body = app(rec, *shared, *call.indices, child)
        close(call.arguments, body, "lam")
      end
      result = app(shared.fetch(position), *fields, *hypotheses)
      close(prefix + branch.fields, result, "lam")
    end

    def reduce_recursor(head, args, ctx)
      count, prefix, arity, branches, k_rule, rules = @recursors.fetch(head[1])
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
      rule = rules.fetch(ctor[1])
      return if all_fields.size < rule.fetch(:fields)
      fields = all_fields.last(rule.fetch(:fields))
      arguments = args.take(prefix) + fields
      body = rule.fetch(:rhs)
      arguments.size.times { body = body.fetch(2) }
      levels = @schemes.fetch(head[1]).first.zip(head[2]).to_h
      substitute_many(Levels.replace(body, levels), arguments)
    end

    def projection_type(name, index, value, ctx, infer_only: false)
      subject_type = infer_only ? known_type(value, ctx) : infer(value, ctx)
      head, args = spine(whnf(subject_type, ctx))
      count, ctor, size, indices = @projections[name]
      unless ctor && head.first == "const" && head[1] == name && args.size == count + indices &&
             index.is_a?(Integer) && index.between?(0, size - 1)
        reject(:invalidProj, "invalid projection", name: name, index: index, term: value,
               projection: proj(name, index, value))
      end
      type = lookup(const(ctor, *head[2]))
      args.take(count).each { |arg| type = substitute(whnf(type, ctx)[2], arg) }
      proof = Levels.equal?(universe(subject_type, ctx), 0)
      (0..index).each do |i|
        _, field, rest = whnf(type, ctx)
        # 後続の型が先行フィールドを使うとき、その射影も正当でなければならない。
        if proof && (i == index || uses_binder?(rest)) && !Levels.equal?(universe(field, ctx), 0)
          reject(:invalidProj, "data projection from Prop", name: name, index: index, term: value,
                 projection: proj(name, index, value))
        end
        return field if i == index
        type = substitute(rest, proj(name, i, value))
      end
    end

    def uses_binder?(term)
      map_vars(term) do |i, depth|
        return true if i == depth
        var(i)
      end
      false
    end

    def reduce_projection(name, index, value, ctx)
      return unless projection_index?(index)
      constructor_field(name, index, whnf(value, ctx))
    end

    # 64 ビット版 Lean の小さい Nat はタグを除く 63 ビットに収まる。
    def projection_index?(index)
      index.is_a?(Integer) && index.between?(0, (1 << 63) - 1)
    end

    # すでにコンストラクタが見えている場合だけ、他のフィールドに触れずに取り出す。
    def constructor_field(name, index, subject)
      return unless projection_index?(index)
      subject = expand_string(subject.last) if subject.first == "str"
      head, args = spine(subject)
      return unless head.first == "const"
      level_params(head[1]) unless @schemes.key?(head[1]) || @types.key?(head)
      return unless @declaration_kinds[head[1]] == :constructor

      # 型検査と違い、簡約では実際のコンストラクタの所属と引数列を見る。
      info = @family_details.fetch(head[1])
      return unless info.fetch(:inductive) == name
      position = info.fetch(:params) + index
      args[position] if position < args.size
    end
  end
end
