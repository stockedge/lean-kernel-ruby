# frozen_string_literal: true

module MiniLean
  # 各辺は [依存先, public import か, import all か]。
  # 実行コードの読み込みとは独立に、宣言の表に必要な情報を求める。
  class ImportGraph
    Access = Data.define(:exported, :all)

    def initialize(dependencies)
      @dependencies = dependencies
    end

    def resolve(imports)
      result = {}
      queue = [[Access.new(true, true), imports]]
      until queue.empty?
        parent, edges = queue.shift
        edges.each do |name, public_edge, all_edge|
          next unless parent.all || public_edge

          old = result[name]
          exported = (parent.exported && public_edge) || old&.exported || false
          all = (parent.all && all_edge) || old&.all || false
          access = Access.new(exported, all)
          next if access == old

          # 別の経路で公開範囲が広がると、その先の依存先も再検査する。
          result[name] = access
          queue << [access, @dependencies.fetch(name)]
        end
      end
      result
    end
  end
end
