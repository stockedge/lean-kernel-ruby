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
    def nested_families(families, parents, params, container)
      containers = []
      add_container_group(container, containers) if container
      families.each_value do |_, constructors|
        constructors.each_value do |signature|
          find_containers(open_params(signature, params), parents, containers)
        end
      end
      # Array T のコンストラクタには List T が現れる。新しく見つけた
      # 容器も順番に調べ、同じ特殊化は add_container_group で一度だけ加える。
      containers.each do |term|
        head, actuals = spine(term)
        @containers.fetch(head[1]).constructors.each do |ctor|
          signature = specialize_signature(ctor, head, actuals)
          find_containers(signature, parents, containers)
        end
      end
      first = parents.first
      containers.each_with_index.map do |term, i|
        signature = infer(close(params, term, "lam"))
        indices, result = telescope(open_params(signature, params))
        raise Error, "expected an indexed type" unless result.first == "sort"
        level = result.last
        raise Error, "nested universe mismatch" unless Levels.equal?(first.level, level)
        Family.new("#{first.name}.rec_#{i + 1}", indices, level, local, [], term)
      end
    end

    # 外側から探索する。List (List T) には別々の motive が二つ要る。
    def find_containers(term, parents, found)
      return unless term.is_a?(Array) && occurs?(term, parents)
      head, args = spine(term)
      if head.first == "const" && @containers.key?(head[1])
        add_container_group(term, found) if args.size == @containers.fetch(head[1]).arity
      end
      term.drop(1).each { |child| find_containers(child, parents, found) }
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
          raise Error, "local variable in nested parameter" if i >= depth
          var(i)
        end
      end
      template.siblings.each do |name|
        instance = app(const(name, *head[2]), *args)
        found << instance unless found.include?(instance)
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
        branch = analyze_branch(group, nested, params, ctor, close(params, signature), levels)
        branch.constructor = app(const(ctor, *head[2]), *actuals)
        nested.cases << branch
      end
    end
  end
end
