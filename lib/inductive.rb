# frozen_string_literal: true

module MiniLean
  module Inductive
    Family = Struct.new(:name, :indices, :level, :motive, :cases, :specialization)

    def self.append_name(parent, child) = Names.append_child(parent, child)

    def recursor_name(family)
      family.specialization ? family.name : Inductive.append_name(family.name, "rec")
    end

    Container = Struct.new(:arity, :constructors, :siblings)
    Branch = Struct.new(:name, :fields, :indices, :calls, :declared_domains)
    Call = Struct.new(:position, :arguments, :target, :indices)

    # families は { 名前 => [型, { コンストラクタ名 => 型 }] }。
    # 重複名も検査できるように、どちらの Hash もペアの配列で渡せる。
    # 共通の先頭引数だけをパラメータとして扱う。
    def inductive(families, parameters: 0, levels: [], container: nil, unsafe: false)
      previous_types = @binder_types
      @binder_types = {}
      previous = [@safety, @remaining_delta, @container_index]
      @container_index = nil
      if unsafe
        @safety = :unsafe
        @remaining_delta = nil
      end
      saved = [@schemes, @recursors, @records, @containers, @projections].map(&:dup)
      # 内部の補助型を作る前に、元の宣言に紛れ込んだ参照を検出する。
      families.each do |name, (type, constructors)|
        validate_closed(name, type, inductive: true)
        constructors.each { |ctor, signature| validate_closed(ctor, signature, inductive: true) }
      end
      check_uniform_occurrences(families, parameters, levels)
      parents = group = expanded = flags = nil
      details = with_levels(levels) do
        params = common_parameters(families, parameters)
        containers = discover_containers(families, params, container)
        validate_parameters(levels)
        expanded, auxiliaries = expand_nested(families, containers, params, levels)
        group = prepare_families(expanded, params)
        flags = recursion_flags(expanded)
        recursive, reflexive = flags
        parents = group.take(families.size)
        register_family_headers(expanded, levels, group, parameters, recursive: recursive)
        check_constructors(expanded, group, params, levels)
        install_recursors(group, params, levels)
        expanded = nil
        restore_nested(group, auxiliaries, params) unless auxiliaries.empty?
        if parameters.positive?
          siblings = parents.map(&:name)
          parents.each do |family|
            @containers[family.name] = Container.new(parameters, family.cases.map(&:name), siblings)
          end
        end
        family_details(group, parents, parameters, recursive, reflexive)
      end
      # 補助再帰子を含め、このブロックで生成した宣言だけを隔離する。
      if unsafe
        added = @schemes.keys - saved.first.keys
        added.each { |name| @restrictions[name] = :unsafe }
      end
      # ブロック全体が成功してから、照会用の宣言種別を公開する。
      families.each do |name, (_, constructors)|
        @declaration_kinds[name] = :inductive
        constructors.each { |ctor, _| @declaration_kinds[ctor] = :constructor }
      end
      details.each_key { |name| @declaration_kinds[name] = :recursor if @recursors.key?(name) }
      @family_details.merge!(details)
      committed = true
    rescue Error => error
      # 呼び出し側には失敗した宣言を残さない。例外には失敗時点の環境を渡す。
      if parents
        error.capture_environment(self)
        # 復元前に失敗した場合、例外に残る環境には補助型も含まれる。
        error.environment&.send(:describe_partial_group, expanded || families, parents, group,
                                 parameters, saved.first, unsafe, flags)
      end
      raise
    ensure
      @binder_types = previous_types
      @safety, @remaining_delta, @container_index = previous
      @schemes, @recursors, @records, @containers, @projections = saved if saved && !committed
    end

    private

    # 例外用の複製にだけ、登録済みの名前の種別と情報を補う。
    # 名前が衝突したら、先に登録できた宣言の情報を保持する。
    def describe_partial_group(families, parents, group, count, previous_schemes, unsafe, flags)
      @binder_types = @container_index = nil
      added = @schemes.keys - previous_schemes.keys
      names = families.map(&:first)
      recursive, reflexive = flags
      publish = lambda do |name, kind, details|
        next unless added.delete(name)
        @declaration_kinds[name] = kind
        @family_details[name] = details
        # 型のヘッダだけでも、次の宣言は入れ子の型として認識できる。
        # 構成子の実体は、この例外環境を使って特殊化する時点で検索する。
        if kind == :inductive && count.positive?
          @containers[name] = Container.new(count, details.fetch(:constructors), names)
        end
        @restrictions[name] = :unsafe if unsafe
      end

      families.each_with_index do |(name, (_, constructors)), index|
        publish.call(name, :inductive, params: count, indices: group[index].indices.size,
          all: names, constructors: constructors.map { |ctor, _| ctor },
          nested: group.size - parents.size, recursive: recursive, reflexive: reflexive)
      end
      group.take(families.size).each do |family|
        family.cases.each_with_index do |branch, index|
          publish.call(branch.name, :constructor, inductive: family.name, index: index,
            params: count, fields: branch.fields.size)
        end
      end
      group.each do |family|
        name = recursor_name(family)
        info = @recursors[name]
        next unless info
        publish.call(name, :recursor, params: count, indices: family.indices.size, all: names,
          motives: group.size, minors: group.sum { |f| f.cases.size }, k: info.k, rules: info.rules.values)
      end
    end

    # 簡約や入れ子の展開で消える出現も、元の宣言の段階で検査する。
    def check_uniform_occurrences(families, count, levels)
      raise Error, "invalid parameter count" unless count.is_a?(Integer) && count >= 0
      raise Error, "invalid inductive datatype, number of parameters is too big" if count >= (1 << 63)
      stack = []
      names = {}
      families.each do |name, (_, constructors)|
        names[name] = true
        constructors.each { |_, type| stack << [type, 0] }
      end
      # スタックから取り出す順序を、宣言の記述順に合わせる。
      stack.reverse!
      seen = {}
      until stack.empty?
        term, depth = stack.pop
        layer = seen[depth] ||= {}.compare_by_identity
        next if layer[term]
        layer[term] = true
        head, args = spine(term)
        if head.first == "const" && names.key?(head[1])
          # 先頭の共通引数は外側の束縛を順に指す。残る添字の中も調べる。
          valid = Levels.match_parameters?(head[2], levels) && depth >= count && args.size >= count &&
                  count.times.all? { |i| args[i] == var(depth - 1 - i) }
          unless valid
            raise Error, "invalid occurrence of datatype '#{Names.kernel_display(head[1])}' being declared: " \
                         "it must be applied to the parameters and universe levels of the mutual declaration"
          end
          args = args.drop(count)
        end
        args.reverse_each { |arg| stack << [arg, depth] }
        case head
        in ["pi" | "lam", domain, body, *]
          stack << [body, depth + 1] << [domain, depth]
        in ["let", type, value, body, *]
          stack << [body, depth + 1] << [value, depth] << [type, depth]
        in ["proj", _, _, body]
          stack << [body, depth]
        in ["mdata", _, body]
          stack << [body, depth]
        else next
        end
      end
    end

    # 相互宣言では一つでも再帰的なフィールドがあれば、全員が再帰的になる。
    # 展開直後なら、まだ検査していない構成子と復元時に消える補助型の両方が見える。
    def recursion_flags(expanded)
      names = expanded.map(&:first)
      recursive = false
      expanded.each do |_, (_, constructors)|
        constructors.each do |_, type|
          while type.first == "pi"
            domain = type[1]
            if mentions_family?(domain, names)
              return [true, true] if domain.first == "pi"
              recursive = true
            end
            type = type[2]
          end
        end
      end
      [recursive, false]
    end

    def family_details(group, parents, parameters, recursive, reflexive)
      details = {}
      names = parents.map(&:name)
      minors = group.sum { |family| family.cases.size }
      group.each do |family|
        common = { params: parameters, indices: family.indices.size, all: names }
        rec = recursor_name(family)
        info = @recursors.fetch(rec)
        details[rec] = common.merge(motives: group.size, minors: minors, k: info.k, rules: info.rules.values)
        next if family.specialization

        details[family.name] = common.merge(constructors: family.cases.map(&:name),
          nested: group.size - parents.size, recursive: recursive, reflexive: reflexive)
        family.cases.each_with_index do |branch, index|
          details[branch.name] = { inductive: family.name, index: index,
                                  params: parameters, fields: branch.fields.size }
        end
      end
      details
    end

    # ここでは型名だけが環境にある。先に書いたコンストラクタも、
    # 同じブロックの全分岐が検査に通るまでは参照できない。
    def check_constructors(families, group, params, levels)
      pending = []
      families.each_with_index do |(_, (_, constructors)), index|
        family = group.fetch(index)
        seen = {}
        constructors.each do |name, type|
          raise Error, "duplicate constructor name '#{Names.kernel_display(name)}'" if seen.key?(name)
          seen[name] = true
          check_name(name)
          # 同じコンストラクタ内では、引数と戻り値に現れる T α の検査結果を共有する。
          with_comparisons { infer(type) }
          family.cases << analyze_branch(group, family, params, name, type, levels)
          pending << [name, type, family.name, family.cases.last.fields.size]
        end
      end
      # 別の型に属する構成子どうしの衝突は、全員の検査後、登録時に分かる。
      pending.each do |name, type, owner, fields|
        check_name(name)
        @schemes[name] = [levels, type, nil]
        @records[owner] = [params.size, name, fields] if @records.key?(owner)
      end
    end

    def common_parameters(families, count)
      if families.empty?
        raise Error, "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type."
      end
      # 入れ子の展開に使う最初の型のパラメータは、簡約前から Π である必要がある。
      first_type, = families.first.last
      params, = telescope(first_type, limit: count)
      if count > params.size
        raise Error, "invalid inductive datatype declaration, incorrect number of parameters"
      end
      params
    end

    def prepare_families(families, params)
      result_level = nil
      families.each_with_index.map do |(name, (type, _)), index|
        check_name(name)
        check_name(Inductive.append_name(name, "rec"))
        with_comparisons { infer(type) } # 相互参照はコンストラクタからのみ許す
        # 型の照合時には、共通パラメータを含む各 Π を弱頭簡約で見つける。
        # 最初の型がパラメータの基準を定める。二つ目からその基準と比較する。
        rest = open_params(type, params, family_header: true, check_domains: index.positive?)
        indices, level = family_indices(rest, result_level, params)
        result_level ||= level
        Family.new(name, indices, level, local, [])
      end
    end

    # 通常の型と入れ子から作る補助型は、同じ相互帰納型のメンバー。
    # 添字の Π だけでなく、最後の Sort も別名や let の中に隠れていることがある。
    def family_indices(rest, expected_level, parameters = [])
      indices, result = telescope(rest) { |part| whnf(part) }
      unless result.first == "sort"
        locals = (parameters + indices).map(&:first)
        error = Error.new("expected a type", kind: :typeExpected,
                          term: abstract_inductive_locals(result, locals))
        error.capture_context(inductive_local_context(parameters, indices), @locals)
        raise error
      end
      level = result.last
      if expected_level && !Levels.equal?(level, expected_level, budget: @budget)
        raise Error, "mutually inductive types must live in the same universe"
      end
      [indices, level]
    end

    # The kernel exception keeps parameters and indices in its local context.
    # Convert local placeholders back to BVars so DiagnosticScope can replace
    # them with the corresponding FVars in the same outer-to-inner order.
    def inductive_local_context(parameters, indices)
      fields = parameters + indices
      locals = fields.map(&:first)
      fields.each_with_index.map do |field, index|
        type = field[1]
        if index >= parameters.size
          locals.take(index).each_with_index do |local, previous|
            type = abstract_local(type, local, index - previous - 1)
          end
        end
        Context::LocalAssumption.new(type, field[2], field[3] || "default")
      end.reverse
    end

    def abstract_inductive_locals(term, locals)
      locals.each_with_index do |local, index|
        term = abstract_local(term, local, locals.size - index - 1)
      end
      term
    end

    # 全員の型を検査し終えてから登録する。polymorphic を通すと infer が二重になる。
    def register_family_headers(families, levels, group, parameter_count, recursive:)
      closed_declaration!
      universes = levels.dup.freeze
      families.each_with_index do |(name, (type, constructors)), index|
        check_name(name) # 同じブロック内の重複も検出する
        @schemes[name] = [universes, type, nil]
        # 構成子の型が未検査でも名前は分かる。射影時にその名前で型を引く。
        if constructors.size == 1
          ctor = constructors.first.first
          indices = group[index].indices.size
          @projections[name] = [parameter_count, ctor, indices]
          # nil は構成子をまだ登録していない印。フィールドがない場合の 0 と区別する。
          @records[name] = [parameter_count, ctor, nil] if indices.zero? && !recursive
        end
      end
    end

    def open_params(type, params, family_header: false, constructor: nil, check_domains: true)
      params.each_with_index do |(x, domain), i|
        type = whnf(type) if family_header
        unless type.first == "pi"
          raise Error, "number of parameters mismatch in inductive datatype declaration" if family_header
          raise Error, "invalid inductive datatype declaration, incorrect number of parameters"
        end
        # 先行引数を束縛し直すと、依存する型も通常の等価判定に渡せる。
        if check_domains
          prefix = params.take(i)
          actual = close(prefix, type[1])
          expected = close(prefix, domain)
          unless equal_terms?(actual, expected)
            raise Error, "parameters of all inductive datatypes must match" if family_header
            if constructor
              raise Error, "arg ##{i + 1} of '#{Names.kernel_display(constructor)}' does not match inductive datatypes parameters'"
            end
            raise Error, "parameter mismatch"
          end
        end
        type = substitute(type[2], x)
      end
      type
    end

    # 名前の出現だけを見るので、同じ部分式は束縛の深さが違っても一度でよい。
    # 注釈のデータや宇宙レベルは式の子ではない。
    def each_subterm(tree)
      stack = [tree]
      seen = {}.compare_by_identity
      until stack.empty?
        term = stack.pop
        next if seen[term]
        seen[term] = true
        next if yield(term) == :prune
        children = Terms::VARIABLE_CHILDREN[term.first]
        children&.reverse_each { |index, _| stack << term[index] }
      end
    end

    def occurs?(tree, group)
      mentions_family?(tree, group.map(&:name))
    end

    def mentions_family?(tree, names)
      each_subterm(tree) do |term|
        return true if term.first == "const" && names.include?(term[1])
      end
      false
    end

    def family_use(term, group, params, levels)
      head, args = spine(term)
      return nil unless head.first == "const" && Levels.match_parameters?(head[2], levels)
      target = group.find { |f| head[1] == f.name }
      return nil unless target && args.size == params.size + target.indices.size
      # 戻り値では型の比較と異なり、同じ変数そのものを要求する。
      return nil unless args.take(params.size) == params.map(&:first)
      indices = args.drop(params.size)
      return nil if indices.any? { |index| occurs?(index, group) }
      [target, indices]
    end

    # 各 Π の手前で型の別名を展開する。引数側は負の位置なので展開前に調べる。
    def check_positivity(domain, group, params, levels, argument)
      _, codomain = telescope(domain) do |part|
        type = whnf(part)
        # 再帰先の候補がなければ、関数の戻り値まで簡約する必要はない。
        return unless occurs?(type, group)
        if type.first == "pi" && occurs?(type[1], group)
          raise Error, "#{argument} has a non positive occurrence of the datatypes being declared"
        end
        type
      end
      unless family_use(codomain, group, params, levels)
        raise Error, "#{argument} contains a non valid occurrence of the datatypes being declared"
      end
    end

    def analyze_branch(group, owner, params, name, type, levels)
      declared_domains = []
      fields, result = telescope(open_params(type, params, constructor: name)) do |part|
        declared_domains << part[1] if part.first == "pi"
        part
      end
      # 宣言の検査には注釈を含む元の型を使う。先行引数は局所変数なので注釈を外す。
      declared_domains.each_with_index do |domain, position|
        display = Names.kernel_display(name)
        argument = "arg ##{params.size + position + 1} of '#{display}'"
        u = field_level(params + fields.take(position), domain)
        unless Levels.zero?(owner.level) || Levels.leq?(u, owner.level)
          raise Error, "universe level of type_of(arg ##{params.size + position + 1}) of '#{display}' " \
                       "is too big for the corresponding inductive datatype"
        end
        check_positivity(domain, group, params, levels, argument) unless @safety == :unsafe
      end
      target, indices = family_use(result, group, params, levels)
      raise Error, "invalid return type for '#{Names.kernel_display(name)}'" unless target == owner
      Branch.new(name, fields, indices, nil, declared_domains)
    end

    # 文脈に戻してから型の宇宙を調べる。外側の Π の宇宙は数えない。
    def field_level(prefix, domain)
      term = close(prefix, domain)
      ctx = []
      prefix.size.times do
        ctx.unshift(term[1])
        term = term[2]
      end
      # コンストラクタ全体は検査済み。ここでは引数の型が属する宇宙だけを求める。
      with_comparisons { known_sort(term, ctx) }
    end

    def small_elimination?(family, params)
      return false if Levels.positive?(family.level) || family.cases.empty?
      return true if family.cases.size > 1
      branch = family.cases.first
      # まず注釈を含む宣言から、証明以外のフィールドをすべて集める。
      data = branch.declared_domains.each_with_index.filter_map do |domain, i|
        level = field_level(params + branch.fields.take(i), domain)
        branch.fields.fetch(i).first unless Levels.zero?(level)
      end
      # 添字そのものとして公開されている値なら、証明から新たな情報は得られない。
      data.any? { |x| !branch.indices.include?(x) }
    end
  end
end
