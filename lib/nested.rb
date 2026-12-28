# frozen_string_literal: true

module MiniLean
  module Inductive
    # 例：Tree → List Tree → Tree。List を Tree 専用に開くと
    # nil と cons が Tree の相互再帰グループの分岐になる。
    def nested_inductive(name, type, constructors, container: nil, parameters: 0, levels: [])
      saved = [@schemes, @recursors, @records].map(&:dup)
      with_levels(levels) do
        group, params = prepare_families({ name => [type, constructors] }, parameters, levels)
        parent = group.first
        containers = []
        add_container_group(container, containers) if container
        constructors.each_value do |signature|
          find_containers(open_params(signature, params), parent, containers)
        end
        containers.each_with_index do |term, i|
          # 容器の引数を固定し、添字の束縛を残した型を得る。
          signature = infer(close(params, term, "lam"))
          indices, result = telescope(open_params(signature, params))
          raise Error, "expected an indexed type" unless result.first == "sort"
          level = result.last
          raise Error, "nested universe mismatch" unless Levels.equal?(parent.level, level)
          group << Family.new("#{name}.rec_#{i + 1}", indices, level, local, [], term)
        end
        constructors.each do |ctor, signature|
          polymorphic(ctor, levels, signature)
          parent.cases << analyze_branch(group, parent, params, ctor, signature, levels)
        end
        group.drop(1).each { |family| specialize_container(group, family, params, levels) }
        install_recursors(group, params, levels)
      end
    rescue Error
      @schemes, @recursors, @records = saved
      raise
    end

    private

    # 外側から探索する。List (List T) には別々の motive が二つ要る。
    def find_containers(term, parent, found)
      return unless term.is_a?(Array) && occurs?(term, [parent])
      head, args = spine(term)
      if head.first == "const" && @containers.key?(head[1])
        add_container_group(term, found) if args.size == @containers.fetch(head[1]).arity
      end
      term.drop(1).each { |child| find_containers(child, parent, found) }
    end

    # 親のフィールドに OddBag しか現れなくても、EvenBag の分岐が必要になる。
    # motive の順序は出現順ではなく、元の mutual ブロックの宣言順で決まる。
    def add_container_group(term, found)
      head, args = spine(term)
      template = @containers.fetch(head[1]) { raise Error, "unknown container" }
      raise Error, "container must be fully applied" unless template.arity == args.size
      template.siblings.each do |name|
        instance = app(const(name, *head[2]), *args)
        found << instance unless found.include?(instance)
      end
    end

    def specialize_container(group, nested, params, levels)
      head, actuals = spine(nested.specialization)
      template = @containers.fetch(head[1])
      template.constructors.each do |ctor|
        signature = lookup(const(ctor, *head[2]))
        actuals.each { |arg| signature = substitute(signature[2], arg) }
        branch = analyze_branch(group, nested, params, ctor, close(params, signature), levels)
        branch.constructor = app(const(ctor, *head[2]), *actuals)
        branch.skip = template.arity
        nested.cases << branch
      end
    end
  end
end
