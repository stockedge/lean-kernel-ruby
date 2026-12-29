# frozen_string_literal: true

require_relative "module_replay"

module ImportGraphProbe
  extend MiniLean::Terms
  module_function

  def compare
    roots = [["Init.Core", false, true], ["Init.Notation", true, false]]
    results = [roots, roots.reverse].map do |imports|
      rows, = ModuleReplay.export("Init.Core", imports: imports)
      visibility = rows.to_h { |_, entry| [entry.fetch("name"), entry.fetch_values("internal", "visibility")] }
      raise "empty import graph" unless rows.access.any? && visibility.any?
      [rows.access, visibility]
    end
    raise "import order changed visibility" unless results.first == results.last
    access, names = results.first
    puts "IMPORTGRAPH #{access.size} modules, #{names.size} names in both orders"
    compare_reduction
  end

  def compare_reduction
    output, status = Open3.capture2e("lean", "tools/ImportReduction.lean")
    abort output unless status.success?
    expected = output.lines.grep(/^IMPORTREDUCE /).map(&:strip)
    actual = [false, true].map do |all|
      rows, = ModuleReplay.export("Init.Prelude", imports: [["Init.Prelude", true, all]])
      name = "Lean.firstFrontendMacroScope"
      replay = ModuleReplay.from_export(rows).checked_branch(roots: [name])
      kernel = replay.imported_environment
      term = const(name)
      unchanged = kernel.kernel_whnf(term) == term
      same = kernel.kernel_is_def_eq?(term, nat(1))
      "IMPORTREDUCE #{all} #{unchanged} #{same} 1"
    end
    raise "Lean #{expected} Ruby #{actual}" unless expected == actual
    puts actual
  end
end

ImportGraphProbe.compare if $PROGRAM_NAME == __FILE__
