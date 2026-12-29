# frozen_string_literal: true

require_relative "name_order"

module MiniLean
  module Inductive
    # 例：Tree → List Tree → Tree。List を Tree 専用に開くと
    # nil と cons が Tree の相互再帰グループの分岐になる。
    def nested_inductive(name, type, constructors, container: nil, parameters: 0, levels: [])
      inductive({ name => [type, constructors] }, parameters: parameters, levels: levels,
                container: container)
    end

    private

    # 同じ容器を共有するときは、最初に見つけた構成子の Π から束縛を引き継ぐ。
    ContainerUse = Data.define(:instance, :source, :type, :constructors)

    # 相互帰納型の全フィールドを同じ順序で走査し、補助型の重複を除く。
    def discover_containers(families, params, container)
      # 型の登録前なので、この段階で参照できるのは宣言に書かれた名前だけ。
      names = families.map(&:first)
      containers = []
      add_container_group(container, containers, families.first.last.first) if container
      families.each do |_, (_, constructors)|
        constructors.each do |_, signature|
          # この段階では先頭の Π を開くだけ。引数型の照合は構成子の型検査後に行う。
          body = open_params(signature, params, check_domains: false)
          find_containers(body, names, containers, signature)
        end
      end
      # Array T のコンストラクタには List T が現れる。新しく見つけた
      # 容器も順番に調べ、同じ特殊化は add_container_group で一度だけ加える。
      containers.each do |use|
        use.constructors.each_value do |signature|
          find_containers(signature, names, containers, use.source)
        end
      end
      containers
    end

    Auxiliary = Data.define(:instance, :constructors, :recursor)

    # List Tree を一時的な型に置き換え、Tree と同じ相互帰納型として検査する。
    def expand_nested(families, containers, params, levels)
      return [families, {}] if containers.empty?

      expanded = families.to_a.dup
      auxiliaries = {}
      serial = 0
      containers.each_with_index do |use, i|
        term = use.instance
        head, = spine(term)
        begin
          serial += 1
          name = Names.nested_auxiliary(head[1], serial)
        end while contains_constant?(name)
        rebind = lambda do |body|
          map_nested_body(use.source, params.size) { abstract_params(body, params) }
        end
        type = rebind.call(use.type)
        constructors = {}
        signatures = use.constructors.map do |ctor, signature|
          temporary = Names.replace_prefix(ctor, head[1], name)
          constructors[temporary] = ctor
          [temporary, rebind.call(signature)]
        end
        expanded << [name, [type, signatures]]
        rec = Inductive.append_name(families.first.first, "rec_#{i + 1}")
        auxiliaries[name] = Auxiliary.new(term, constructors, rec)
      end
      replacements = auxiliaries.to_h do |name, aux|
        [abstract_params(aux.instance, params), app(const(name, *levels), *params.map(&:first))]
      end
      rewritten = expanded.map do |name, (type, constructors)|
        cases = constructors.map do |ctor, signature|
          [ctor, replace_containers(signature, replacements, params)]
        end
        [name, [type, cases]]
      end
      [rewritten, auxiliaries]
    end

    # 外側から探索する。List (List T) には別々の motive が二つ要る。
    def find_containers(term, names, found, source)
      each_subterm(term) do |node|
        next unless node.first == "app"
        head, args = spine(node)
        next unless head.first == "const"
        template = @containers[head[1]]
        next unless template && args.size >= template.arity
        # 添字を除いた共通引数だけで容器を選ぶ。公式の replace_if_nested と同じく、
        # 置き換えた部分の内側は、後で容器の構成子に現れたときに探索する。
        instance = app(head, *args.take(template.arity))
        next unless mentions_family?(instance, names)
        add_container_group(instance, found, source)
        :prune
      end
    end

    # 親のフィールドに OddBag しか現れなくても、EvenBag の分岐が必要になる。
    # motive の順序は出現順ではなく、元の mutual ブロックの宣言順で決まる。
    def add_container_group(term, found, source)
      head, args = spine(term)
      template = @containers.fetch(head[1]) { raise Error, "unknown container" }
      raise Error, "container must be fully applied" unless template.arity == args.size
      # 親の共通引数はすでに local に置換済み。ここで外側を指す var は
      # コンストラクタ固有の変数なので、独立した補助型に持ち出せない。
      args.each do |argument|
        map_vars(argument) do |i, depth|
          if i >= depth
            raise Error, "invalid nested inductive datatype '#{Names.kernel_display(head[1])}', " \
                         "nested inductive datatypes parameters cannot contain local variables."
          end
          var(i)
        end
      end
      template.siblings.each do |name|
        instance = app(const(name, *head[2]), *args)
        next if found.any? { |other| same_container?(instance, other.instance) }
        # 発見した時点で相互宣言の各型を特殊化する。後続のフィールドを
        # 調べる前に、共通パラメータを正しく取り出せるかが決まる。
        type = specialize_signature(name, head, args)
        constructors = @containers.fetch(name).constructors.to_h do |ctor|
          [ctor, specialize_signature(ctor, head, args)]
        end
        found << ContainerUse.new(instance, source, type, constructors)
      end
    end

    # 補助型を選ぶときは束縛名と暗黙指定だけを無視し、β 簡約は行わない。
    def container_id(term)
      @container_index ||= TermIndex.new(ignore_binder_names: true)
      @container_index.id(term)
    end

    def same_container?(left, right) = container_id(left) == container_id(right)

    def abstract_params(instance, params)
      params.reverse_each.with_index do |(x, *), i|
        instance = abstract_local(instance, x, i)
      end
      instance
    end

    # 同じ共通パラメータでも、フィールドの位置によって束縛変数の番号は変わる。
    def replace_containers(type, replacements, params)
      by_depth = Hash.new do |table, depth|
        table[depth] = replacements.to_h do |template, replacement|
          [container_id(shift(template, depth)), shift(abstract_params(replacement, params), depth)]
        end
      end
      replace = lambda do |term, depth|
        next unless term.first == "app"
        replace_container_prefix(term, by_depth[depth])
      end
      map_nested_body(type, params.size) do |body|
        rewrite_atoms(body, 0, {}, replace: replace) { |atom, _| atom }
      end
    end

    # Box Tree n の場合、Box Tree を探し当てた時点で探索を止める。
    # 添字 n の内部に別の置換候補があっても、そのまま補助型に渡す。
    def replace_container_prefix(term, table)
      indices = []
      while term.first == "app"
        replacement = table[container_id(term)]
        return app(replacement, *indices.reverse) if replacement
        indices << term[2]
        term = term[1]
      end
      nil
    end

    # 補助型を元の型に戻した後、公開する型と計算規則の右辺を改めて型検査する。
    def check_restored_declarations(group)
      with_comparisons do
        group.each do |family|
          next if family.specialization
          family.cases.each do |branch|
            levels, type = @schemes.fetch(branch.name)
            with_levels(levels) { infer(type) }
          end
        end
        group.each do |family|
          name = recursor_name(family)
          infer(@schemes.fetch(name)[1])
          @recursors.fetch(name).rules.each_value { |rule| infer(rule.fetch(:rhs)) }
        end
      end
    end

    def specialize_signature(name, head, actuals)
      # この段階は既存の型の特殊化だけを行う。元の適用の宇宙引数の
      # 個数と安全性は、補助型を取り除いた後に infer(aux.instance) で検査する。
      levels, signature = @schemes.fetch(name) do
        # 例外の環境では、型が列挙する構成子や相互宣言の一部がまだ存在しない。
        reject(:unknownConstant, "unknown: #{name}", name: name)
      end
      supplied = head[2]
      mapping = Levels.substitution(levels.take(supplied.size), supplied, @params)
      signature = Levels.replace(signature, mapping)
      # instantiate_pi_params は簡約前の Π を数え、最後に一括で代入する。
      actuals.size.times do
        unless signature.first == "pi"
          raise Error, "invalid nested inductive datatype, ill-formed declaration"
        end
        signature = signature[2]
      end
      substitute_many(signature, actuals)
    end

    # 展開と復元のどちらでも、先頭の共通パラメータの型や暗黙指定は書き換えない。
    def map_nested_body(term, count)
      tag = term.first
      binders = Array.new(count) do
        unless %w[pi lam].include?(term.first)
          raise Error, "failed to restore nested inductive types, fewer binders than parameters"
        end
        binder = term
        term = binder[2]
        binder
      end

      body = yield term
      binders.reverse_each { |binder| body = [tag, binder[1], body, *binder.drop(3)] }
      body
    end

    # テンプレートの #0 は最後の共通パラメータ。内側の束縛だけを数えてずらす。
    def restore_nested_term(term, count, templates, names)
      replace = lambda do |node, depth|
        next unless node.first == "app" || node.first == "const"
        head, args = spine(node)
        next unless head.first == "const" && templates.key?(head[1])
        template, kind = templates.fetch(head[1])
        if args.size < count
          raise Error, "failed to restore nested inductive types, auxiliary #{kind} is not applied to all parameters"
        end
        app(shift(template, depth), *args.drop(count))
      end
      map_nested_body(term, count) do |body|
        rewrite_atoms(body, 0, {}, replace: replace) do |atom, _|
          atom.first == "const" && names.key?(atom[1]) ? const(names.fetch(atom[1]), *atom[2]) : atom
        end
      end
    end

    # 公開名の衝突を報告する環境に、検査専用の宣言を残さない。
    # 再帰子の型と規則は、公開名への変換が済むまで手元に保存する。
    def detach_nested_declarations(group, auxiliaries)
      auxiliaries.each do |name, aux|
        @schemes.delete(name)
        aux.constructors.each_key { |ctor| @schemes.delete(ctor) }
        @records.delete(name)
        @projections.delete(name)
      end
      group.to_h do |family|
        name = recursor_name(family)
        [name, [@schemes.delete(name), @recursors.delete(name)]]
      end
    end

    # 補助型・補助構成子には共通パラメータを代入し、再帰子には公開名を付ける。
    def restore_nested(group, auxiliaries, params)
      templates = {}
      names = {}
      auxiliaries.each do |name, aux|
        head, args = spine(aux.instance)
        templates[name] = [abstract_params(aux.instance, params), "type"]
        aux.constructors.each do |temporary, original|
          ctor = app(const(original, *head[2]), *args)
          templates[temporary] = [abstract_params(ctor, params), "constructor"]
        end
        names[Inductive.append_name(name, "rec")] = aux.recursor
      end
      restore = ->(term) { restore_nested_term(term, params.size, templates, names) }
      pending = detach_nested_declarations(group, auxiliaries)
      group.each do |family|
        aux = auxiliaries[family.name]
        old = recursor_name(family)
        name = names.fetch(old, old)
        (levels, type), rec = pending.fetch(old)
        restored_type = restore.call(type)
        rules = rec.rules.to_h do |ctor, rule|
          original = aux ? aux.constructors.fetch(ctor) : ctor
          [original, rule.merge(constructor: original, rhs: restore.call(rule.fetch(:rhs)))]
        end
        major = aux ? spine(aux.instance).first[1] : family.name
        check_name(name)
        @schemes[name] = [levels, restored_type, nil]
        @recursors[name] = rec.with(family: major, rules: rules)
        if aux
          family.specialization = aux.instance
          family.name = name
        else
          family.cases.each do |branch|
            us, signature = @schemes.fetch(branch.name)
            @schemes[branch.name] = [us, restore.call(signature), nil]
          end
        end
      end
      # 名前順を使うのは復元後の検査だけ。再帰子の番号と分岐の順序は変えない。
      with_comparisons do
        auxiliaries.keys.sort_by { |name| NameOrder.key(name) }.each do |name|
          infer(auxiliaries.fetch(name).instance)
        end
      end
      with_levels(@schemes.fetch(recursor_name(group.first)).first) { check_restored_declarations(group) }
    end
  end
end
