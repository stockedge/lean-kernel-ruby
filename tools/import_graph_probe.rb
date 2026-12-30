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
    compare_meta_order
    compare_reduction
    compare_theorem_views
  end

  # Init.SizeOf は Init.Tactics を非公開で読み込む。meta のときだけ
  # その実行用コードが必要になり、宣言を公開しないまま番号を一つ使う。
  def compare_meta_order
    [false, true].each do |meta|
      target = "Init.SizeOf"
      rows, = ModuleReplay.export(target, imports: [[target, true, false, meta]])
      names = rows.environment_options.fetch(:import_header).names
      raise "wrong IR dependency" unless names.include?("Init.Tactics") == meta
      raise "private declarations leaked" if rows.access.key?("Init.Tactics")
      puts "IMPORTMETA #{meta} #{target} #{names.index(target)} #{rows.access.size} declaration tables"
      # この名前は Init.Tactics の .ir にだけ載り、通常の宣言表には届かない。
      key = "Lean.Parser.Syntax.exact?"
      header = rows.environment_options.fetch(:import_header)
      raise "unexpected visible declaration" if header.origins.key?(key)
      origin = ModuleReplay.from_export(rows).imported_environment.module_name_for(key)
      raise "wrong IR-only origin" unless origin == (meta ? "Init.Tactics" : nil)
      puts "IMPORTEXTRA #{meta} #{header.extras.size} #{origin || 'none'}"
    end
  end

  # 両方のモジュールが同じ命題を別々に証明する。公開するのは片方だけ。
  def compare_theorem_views
    name = "List.drop.eq_def"
    visible = "Init.Data.Array.GetLit"
    private_source = "Init.Data.List.TakeDrop"
    native = compare_native_theorem_views
    roots = [[visible, true, false], [private_source, false, false]]
    [roots, roots.reverse].each do |imports|
      rows, = ModuleReplay.export(visible, imports: imports)
      # merge_modules で Lean が返した二つの本体との一致を確認する。
      replay = ModuleReplay.from_export(rows, steps: 2_000_000)
      results = replay.run(roots: [name], compare_metadata: true)
      raise "proof failed: #{results[name]}" unless results.fetch(name).first == "checked"

      env = replay.imported_environment.async_environment(module_mode: true)
      internal = env.find_constant(name)
      published = env.set_exporting(true).find_constant(name)
      raise "expected two proofs" if internal.value == published.value
      unless internal.levels.map(&:to_s) == native.fetch(:levels) &&
          published.levels.map(&:to_s) == native.fetch(:levels) &&
          (internal.type == published.type) == native.fetch(:types_equal) &&
          (internal.value == published.value) == native.fetch(:proofs_equal)
        raise "native Lean import views differ from Ruby"
      end
      { visible => published, private_source => internal }.each do |source, info|
        _, entry = rows.find { |mod, row| mod == source && row["name"] == name }
        expected = Signature.new(name, entry.fetch("type"), entry.fetch("levels"),
                                 entry.fetch("body"), nodes: entry.fetch("nodes"), preserve_levels: true)
        raise "wrong proof from #{source}" unless info.type == expected.type && info.value == expected.proof
      end
      puts "IMPORTPROOF #{imports.first.first} #{name} #{results.size} declarations"
    end
  end

  # Ask Lean's real imported Environment for both lookup views with the same import flags.
  def compare_native_theorem_views
    output, status = Open3.capture2e("lean", "tools/import_graph_theorem_views.lean")
    raise "Lean theorem-view probe failed: #{output}" unless status.success?

    line = output.lines.find { |candidate| candidate.start_with?("IGVIEW ") }
    match = line&.match(/\AIGVIEW internal=\[(.*?)\] public=\[(.*?)\] typeEq=(true|false) proofEq=(true|false)\s*\z/)
    raise "malformed Lean theorem-view probe: #{output}" unless match
    raise "native Lean has differing universe parameter names" unless match[1] == match[2]

    { levels: match[1].empty? ? [] : match[1].split(",").map(&:strip),
      types_equal: match[3] == "true", proofs_equal: match[4] == "true" }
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
