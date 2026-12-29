# frozen_string_literal: true

require_relative "module_replay"
require "tmpdir"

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

  def lean_reductions
    Dir.mktmpdir("empty-import") do |dir|
      file = File.join(dir, "EmptyImport.olean")
      output, status = Open3.capture2e("lean", "-o", file, "tools/EmptyImport.lean")
      abort output unless status.success?
      path = [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR)
      output, status = Open3.capture2e({ "LEAN_PATH" => path }, "lean", "tools/ImportReduction.lean")
      abort output unless status.success?
      output
    end
  end

  def quotient_rows
    n, z, x = const("Nat"), nat(0), nat(7)
    q = app(const("Quot.mk", 1), n, z, x)
    term = app(const("Quot.ind", 1), n, z, n, lam(n, var(0)), q)
    [[], ["EmptyImport"]].map do |names|
      edges = JSON.generate(names.map { |name| [name, [false, false]] })
      header = "MODULES []\nIMODULES #{JSON.generate(names)}\nROOTS #{edges}\nEFFECTIVE #{edges}\n"
      header << "EDGES [\"EmptyImport\",[]]\n" unless names.empty?
      kernel = ModuleReplay.from_export(ModuleExport.new([], header)).imported_environment
      reduced = kernel.kernel_whnf(term) == x
      "IMPORTQUOT #{names.size} #{kernel.quotient_initialized?} #{kernel.contains_constant?('Quot')} #{reduced}"
    end
  end

  def compare_reduction
    output = lean_reductions
    quotient = output.lines.grep(/^IMPORTQUOT /).map(&:strip)
    raise "quotient initialization mismatch: #{quotient}" unless quotient == quotient_rows
    puts quotient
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
