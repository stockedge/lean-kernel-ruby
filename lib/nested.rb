# frozen_string_literal: true

module MiniLean
  module Inductive
    # 例：Tree → List Tree → Tree。List を Tree 専用に開くと
    # nil と cons が Tree の相互再帰グループの分岐になる。
    def nested_inductive(name, type, constructors, container: nil, parameters: 0, levels: [])
      inductive({ name => [type, constructors] }, parameters: parameters, levels: levels,
                container: container)
    end

    private

    # 相互帰納型の全フィールドを同じ順序で走査し、補助型の重複を除く。
    def discover_containers(families, params, container)
      # 型の登録前なので、この段階で参照できるのは宣言に書かれた名前だけ。
      names = families.map(&:first)
      containers = []
      add_container_group(container, containers) if container
      families.each do |_, (_, constructors)|
        constructors.each do |_, signature|
          # この段階では先頭の Π を開くだけ。引数型の照合は構成子の型検査後に行う。
          find_containers(open_params(signature, params, check_domains: false), names, containers)
        end
      end
      # Array T のコンストラクタには List T が現れる。新しく見つけた
      # 容器も順番に調べ、同じ特殊化は add_container_group で一度だけ加える。
      containers.each do |term|
        head, actuals = spine(term)
        @containers.fetch(head[1]).constructors.each do |ctor|
          signature = specialize_signature(ctor, head, actuals)
          find_containers(signature, names, containers)
        end
      end
      containers
    end

    # 親の型を登録してから、容器の型を推論して補助型の添字を求める。
    def nested_families(containers, first, params)
      containers.each_with_index.map do |term, i|
        signature = infer(close(params, term, "lam"))
        indices, level = family_indices(open_params(signature, params), first.level)
        name = Inductive.append_name(first.name, "rec_#{i + 1}")
        Family.new(name, indices, level, local, [], term)
      end
    end

    # 外側から探索する。List (List T) には別々の motive が二つ要る。
    def find_containers(term, names, found)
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
        add_container_group(instance, found)
        :prune
      end
    end

    # 親のフィールドに OddBag しか現れなくても、EvenBag の分岐が必要になる。
    # motive の順序は出現順ではなく、元の mutual ブロックの宣言順で決まる。
    def add_container_group(term, found)
      head, args = spine(term)
      template = @containers.fetch(head[1]) { raise Error, "unknown container" }
      raise Error, "container must be fully applied" unless template.arity == args.size
      # 親の共通引数はすでに local に置換済み。ここで外側を指す var は
      # コンストラクタ固有の変数なので、独立した補助型に持ち出せない。
      args.each do |argument|
        map_vars(argument) do |i, depth|
          if i >= depth
            raise Error, "invalid nested inductive datatype '#{head[1]}', " \
                         "nested inductive datatypes parameters cannot contain local variables."
          end
          var(i)
        end
      end
      template.siblings.each do |name|
        instance = app(const(name, *head[2]), *args)
        found << instance unless found.any? { |other| same_container?(instance, other) }
      end
    end

    # 補助型を選ぶときは束縛名と暗黙指定だけを無視し、β 簡約は行わない。
    def container_id(term)
      @container_index ||= TermIndex.new(ignore_binder_names: true)
      @container_index.id(term)
    end

    def same_container?(left, right) = container_id(left) == container_id(right)

    # 同じ補助型を元の式に戻すと、すべての出現が最初の束縛名を持つ。
    # 共通パラメータを外側の変数番号に戻し、各フィールドの深さに合わせる。
    def restore_containers(type, group, params)
      instances = group.filter_map(&:specialization)
      return type if instances.empty?

      templates = instances.map do |instance|
        params.reverse_each.with_index do |(x, *), i|
          instance = abstract_local(instance, x, i)
        end
        instance
      end
      by_depth = Hash.new do |table, depth|
        table[depth] = templates.to_h do |template|
          shifted = shift(template, depth - params.size)
          [container_id(shifted), shifted]
        end
      end
      replace = lambda do |term, depth|
        next unless term.first == "app" && depth >= params.size
        by_depth[depth][container_id(term)]
      end
      rewrite_atoms(type, 0, {}, replace: replace) { |atom, _| atom }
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

    def specialize_signature(ctor, head, actuals)
      signature = lookup(const(ctor, *head[2]))
      actuals.each { |arg| signature = substitute(signature[2], arg) }
      signature
    end

    def specialize_container(group, nested, params, levels)
      head, actuals = spine(nested.specialization)
      template = @containers.fetch(head[1])
      template.constructors.each do |ctor|
        signature = specialize_signature(ctor, head, actuals)
        restored = restore_containers(close(params, signature), group, params)
        branch = analyze_branch(group, nested, params, ctor, restored, levels)
        branch.constructor = app(const(ctor, *head[2]), *actuals)
        nested.cases << branch
      end
    end
  end
end
