# frozen_string_literal: true

module MiniLean
  # 各辺は [依存先, public import か, import all か, meta import か]。
  # Lean の importModulesCore が .exported で読み込む順序と公開範囲を求める。
  class ImportGraph
    Access = Data.define(:exported, :all)
    Plan = Data.define(:names, :access)

    # meta import の依存先は、宣言が見えなくても実行用の中間表現が必要になる。
    State = Data.define(:exported, :all, :data, :ir) do
      def follow(edge)
        _, publish, everything, meta = edge
        needs_data = data && (publish || all)
        needs_ir = ir || (needs_data && !!meta)
        return unless needs_data || needs_ir

        State.new(exported && publish, all && everything, needs_data, needs_ir)
      end

      def merge(old)
        return self unless old

        State.new(exported || old.exported, all || old.all, data || old.data, ir || old.ir)
      end
    end

    def initialize(dependencies)
      @dependencies = dependencies
    end

    def resolve(imports)
      plan(imports).access
    end

    def plan(imports)
      names = []
      states = {}
      root = State.new(true, true, true, false)
      stack = imports.reverse.map { |edge| [root, edge] }
      until stack.empty?
        parent, edge = stack.pop
        # 親の番号は、最初に見つけた依存先をすべて登録してから確定する。
        if parent.nil?
          names << edge
          next
        end

        incoming = parent.follow(edge)
        next unless incoming
        name = edge.first
        old = states[name]
        state = incoming.merge(old)
        next if state == old

        # 後で import all に昇格しても、既に割り当てた番号は変えない。
        states[name] = state
        stack << [nil, name] unless old
        @dependencies.fetch(name).reverse_each { |child| stack << [state, child] }
      end

      access = {}
      states.each do |name, state|
        access[name] = Access.new(state.exported, state.all) if state.data
      end
      Plan.new(names, access)
    end
  end
end
