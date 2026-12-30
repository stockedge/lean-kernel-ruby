# frozen_string_literal: true

module MiniLean
  module Inductive
    Recursor = Data.define(:parameters, :prefix, :arity, :family, :large, :k, :rules)

    # 公式 Kernel.inductive_is_stuck と同じく、major premise を WHNF にしてから
    # callback に渡す。K 規則では WHNF まで進めるが、stuck 判定 callback は呼ばない。
    def inductive_is_stuck(term, ctx = [], whnf: nil, is_stuck: nil, &block)
      callback = is_stuck || block
      unless callback.respond_to?(:call)
        raise ArgumentError, "is_stuck callback is required"
      end

      recursor, args = spine(term)
      return unless recursor.first == "const"

      rec = @recursors[recursor[1]]
      return unless rec

      major_index = rec.arity - 1
      return if args.size <= major_index

      major = whnf ? whnf.call(args.fetch(major_index)) : self.whnf(args.fetch(major_index), ctx)
      return if rec.k

      callback.call(major)
    end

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

    # 分岐の型と計算規則では束縛が異なる。各段階で再帰引数を選び、
    # その変数の型から新しい束縛変数と添字を取り出す。
    def recursor_branch(branch, group, params, levels)
      result = branch.dup
      result.calls = branch.fields.each_with_index.filter_map do |(_, domain), position|
        # 再帰先を探す段階では宣言時の型、仮定を組み立てる段階では局所変数の型を使う。
        declared = branch.declared_domains.fetch(position)
        _, target = telescope(declared) { |part| whnf(part) }
        next unless family_use(target, group, params, levels)

        field_type = infer(var(0), [domain])
        arguments, codomain = telescope(field_type) { |part| whnf(part) }
        child, indices = family_use(codomain, group, params, levels)
        Call.new(position, arguments, child, indices)
      end
      result
    end

    # 全型の motive、全コンストラクタの分岐、最後に対象の添字と値を並べる。
    def install_recursors(group, params, levels)
      # 相互帰納型が Prop になり得るときは、各型が空または単一分岐でも
      # データへの除去を許さない。全メンバーの結果宇宙は検査済みで等しい。
      restricted = if group.one?
                     small_elimination?(group.first, params)
                   else
                     !Levels.positive?(group.first.level)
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
          label = branch.name.delete_prefix(Inductive.append_name(family.name, ""))
          branch = recursor_branch(branch, group, params, levels)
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
        k_rule = group.one? && family.cases.one? && branch.fields.empty? && Levels.zero?(family.level)
        cases = branches.fetch(family.name, {})
        rules = cases.to_h do |ctor, (position, alternative)|
          alternative = recursor_branch(alternative, group, params, levels)
          rhs = rule_body(prefix, position, alternative, rec_levels)
          [ctor, { constructor: ctor, fields: alternative.fields.size, rhs: rhs }]
        end
        @recursors[name] = Recursor.new(params.size, prefix.size, inputs.size, family.name,
                                        !restricted, k_rule, rules)
      end
      # 相互再帰先をすべて登録してから、実際の簡約器で規則を検査する。
      with_levels(rec_levels) do
        group.each do |family|
          rec = app(const(recursor_name(family), *rec_levels), *prefix.map(&:first))
          family.cases.each do |branch|
            ctor = app(const(branch.name, *levels), *arguments)
            major = app(ctor, *branch.fields.map(&:first))
            lhs = app(rec, *branch.indices, major)
            check_rule_type(branch.name, prefix + branch.fields, lhs)
          end
        end
      end
    end

    # 任意のパラメータ・動機・分岐・フィールドを仮定したまま、簡約前後の型を比べる。
    def check_rule_type(name, bindings, lhs)
      term = close(bindings, lhs, "lam")
      context = []
      bindings.size.times do
        context.unshift(term[1])
        term = term[2]
      end
      with_comparisons do
        expected = known_type(term, context)
        reduced = whnf(term, context)
        actual = known_type(reduced, context)
        unless equal_terms?(actual, expected, context)
          raise Error, "generated recursor computation rule for '#{Names.kernel_display(name)}' is not type-preserving"
        end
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
      app(const(family.name, *levels), *params, *family.indices.map(&:first))
    end

    def branch_type(branch, family, levels, params, motives)
      xs = branch.fields.map(&:first)
      constructor = app(const(branch.name, *levels), *params)
      value = app(constructor, *xs)
      hypotheses = branch.calls.map do |call|
        child = app(xs.fetch(call.position), *call.arguments.map(&:first))
        goal = app(motives.fetch(call.target.name), *call.indices, child)
        field_name = branch.fields.fetch(call.position)[2] || "_"
        [local, close(call.arguments, goal), Names.append_after(field_name, "_ih")]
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

    # whnf は型検査を経ずに呼べる。宇宙引数がそろわない規則は適用しない。
    def recursor_levels_match?(head)
      name, levels = head[1], head[2]
      @recursors.key?(name) && @schemes.fetch(name).first.size == levels.size
    end

    def reduce_recursor(head, args, ctx, cheap_rec: false, cheap_proj: false)
      rec = @recursors.fetch(head[1])
      return if args.size < rec.arity
      normalize_major = if cheap_rec
                          ->(term) { whnf_core(term, ctx, cheap_rec: true, cheap_proj: cheap_proj) }
                        else
                          ->(term) { whnf(term, ctx) }
                        end
      record = rec.family
      major_index = rec.arity - 1
      subject = args.fetch(major_index)
      # K は主引数を構成子で置き換える。分岐の適用は通常の計算規則に任せる。
      subject = k_constructor(subject, rec, ctx, normalize_major: normalize_major) || subject if rec.k
      type = known_type(subject, ctx)
      # 証明を展開せずに、構成子の形または構造体の η 規則を使う。
      subject = normalize_major.call(subject) unless proposition?(type, ctx)
      # 公式版ではリテラル変換と構造体の η 展開は別々の分岐。
      # String.ofList が構成子まで簡約できなくても、続けて η 展開はしない。
      literal = %w[nat str].include?(subject.first)
      case subject.first
      when "nat"
        n = subject.last
        subject = n.zero? ? const("Nat.zero") : app(const("Nat.succ"), nat(n - 1))
      when "str"
        subject = expand_string(subject.last)
      end
      ctor, all_fields = spine(subject)
      # データへの除去が許される構造体なら、変数 x を mk x.1 … x.n として扱える。
      rule = rec.rules[ctor[1]] if ctor.first == "const"
      if rule
        return if all_fields.size < rule.fetch(:fields)
        fields = all_fields.last(rule.fetch(:fields))
      elsif !literal && @records.key?(record)
        # η 展開の可否は簡約後の主引数で調べる。別の構成子は展開しない。
        return if ctor.first == "const" && @declaration_kinds[ctor[1]] == :constructor
        type_head = spine(normalize_major.call(known_type(subject, ctx))).first
        return unless type_head.first == "const" && type_head[1] == record && rec.large
        rule = rec.rules.values.first
        fields = Array.new(rule.fetch(:fields)) { |i| proj(record, i, subject) }
      else
        return
      end
      return unless recursor_levels_match?(head)
      arguments = args.take(rec.prefix) + fields
      body = rule.fetch(:rhs)
      levels = Levels.substitution(@schemes.fetch(head[1]).first, head[2], @params)
      # 公式の計算規則は λ 式。実引数を付けて通常の β 簡約に渡す。
      reduced = app(Levels.replace(body, levels), *arguments)
      app(reduced, *args.drop(rec.arity))
    end

    # K は再帰子に渡された添字ではなく、証明の型と構成子の型を比較する。
    def k_constructor(subject, rec, ctx, normalize_major: ->(term) { whnf(term, ctx) })
      actual = normalize_major.call(known_type(subject, ctx))
      head, args = spine(actual)
      return unless head.first == "const" && head[1] == rec.family && args.size >= rec.parameters

      # 定義的等価性の判定で消える変数も、簡約前の添字に残っていれば K を保留する。
      # 共通パラメータと宇宙レベルはこの検査の対象外。
      args.drop(rec.parameters).each do |index|
        each_subterm(index) { |part| return if part.first == "mvar" }
      end

      constructor = rec.rules.keys.first
      candidate = app(const(constructor, *head[2]), *args.take(rec.parameters))
      candidate if equal_terms?(actual, known_type(candidate, ctx), ctx)
    end

    def projected_field_type(name, index, value, subject_type, ctx)
      head, args = spine(subject_type)
      # リテラルの型名は空の環境でも分かる。型宣言の有無は名前の照合後に調べる。
      matches = projection_index?(index) && head.first == "const" && head[1] == name
      level_params(name) if matches && !@schemes.key?(name) && !@types.key?(head)
      invalid = lambda do |message = "invalid projection"|
        reject(:invalidProj, message, name: name, index: index, term: value,
               projection: proj(name, index, value))
      end
      count, ctor, indices = @projections[name]
      invalid.call unless matches && ctor && args.size == count + indices

      # Π を一つずつ開く。戻り値の型まで来たら、それ以上のフィールドはない。
      next_binder = lambda do |remaining|
        binder = whnf(remaining, ctx)
        invalid.call unless binder.first == "pi"
        binder
      end
      type = lookup(const(ctor, *head[2]), infer_only: true)
      args.take(count).each { |arg| type = substitute(next_binder.call(type)[2], arg) }
      proof = proposition?(subject_type, ctx)
      (0..index).each do |i|
        _, field, rest = next_binder.call(type)
        # Prop 消去の可否では、残りの型がこのフィールドを使うかだけを調べる。
        depends_on_field = proof && i != index && uses_binder?(rest)
        if proof && (i == index || depends_on_field) && !proposition?(field, ctx)
          invalid.call("data projection from Prop")
        end
        return field if i == index
        # 代入では外側変数も含む loose bvar を見て、binder 除去時に添字を下げる。
        has_loose = has_loose_bvars?(rest)
        type = has_loose ? substitute(rest, proj(name, i, value)) : rest
      end
    end

    def has_loose_bvars?(term)
      map_vars(term) do |i, depth|
        return true if i >= depth
        var(i)
      end
      false
    end

    def uses_binder?(term)
      map_vars(term) do |i, depth|
        return true if i == depth
        var(i)
      end
      false
    end

    def reduce_projection(name, index, value, ctx, normalizer: nil)
      return unless projection_index?(index)
      constructor_field(name, index, (normalizer || ->(term) { whnf(term, ctx) }).call(value))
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
