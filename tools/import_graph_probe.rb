# frozen_string_literal: true

require_relative "module_replay"

module ImportGraphProbe
  module_function

  def compare
    roots = [["Init.Core", false, true], ["Init.Notation", true, false]]
    results = [roots, roots.reverse].map do |imports|
      rows, = ModuleReplay.export("Init.Core", imports: imports)
      visibility = rows.to_h { |_, entry| [entry.fetch("name"), entry.fetch("visibility")] }
      raise "empty import graph" unless rows.access.any? && visibility.any?
      [rows.access, visibility]
    end
    raise "import order changed visibility" unless results.first == results.last
    access, names = results.first
    puts "IMPORTGRAPH #{access.size} modules, #{names.size} names in both orders"
  end
end

ImportGraphProbe.compare if $PROGRAM_NAME == __FILE__
