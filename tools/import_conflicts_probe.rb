# frozen_string_literal: true

require "tmpdir"
require_relative "module_replay"
require_relative "olean"

module ImportConflictsProbe
  module_function

  CASES = {
    "Explicit" => "theorem shared (P : Prop) (h : P) : P := h",
    "Implicit" => "theorem shared {Q : Prop} (q : Q) : Q := q",
    "Signature" => "axiom shared (P : Prop) (h : P) : P",
    "UnsafeSig" => "unsafe axiom shared (P : Prop) (h : P) : P",
    "DataA" => "axiom shared : Prop", "DataB" => "axiom shared : Prop",
    "DefA" => "def shared : Prop → Prop := fun x => x",
    "DefB" => "def shared : Prop → Prop := fun x => x",
    "PredA" => "axiom shared (P : Prop) : Holds P",
    "PredB" => "axiom shared (Q : Prop) : Holds Q",
    "LevelA" => "axiom shared.{u} : Sort u",
    "LevelB" => "axiom shared.{v} : Sort v"
  }.freeze

  def lean(dir, *args, **options)
    env = { "LEAN_PATH" => [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR),
            "CONFLICT_MODULES" => CASES.keys.join(" ") }
    out, status = Open3.capture2e(env.merge(options), "lean", *args, chdir: dir)
    raise out unless status.success?
    out
  end

  def observations(dir)
    sources = { "Common" => "axiom Holds : Prop → Prop" }.merge(CASES)
    sources.each do |name, body|
      header = name == "Common" ? "prelude" : "prelude\nimport Common"
      File.write(File.join(dir, "#{name}.lean"), "#{header}\n#{body}\n")
      lean(dir, "-o", "#{name}.olean", "#{name}.lean")
    end
    parts = %w[Export ImportConflicts].map { |n| File.read(File.join(__dir__, "#{n}.lean"), encoding: "UTF-8") }
    File.write(File.join(dir, "Observe.lean"), (["import Lean.CoreM"] + parts).join("\n"))
    lean(dir, "Observe.lean").lines
  end

  def compare_views(dir)
    sources = {
      "BasePred" => "axiom Holds : Prop → Prop",
      "Visible" => "theorem shared (P : Prop) (h : Holds P) : Holds P := h",
      "LocalProof" => "theorem shared {Q : Prop} (q : Holds Q) : Holds Q := q"
    }
    sources.each do |name, body|
      header = name == "BasePred" ? "" : "public import BasePred\n"
      File.write(File.join(dir, "#{name}.lean"), "module\nprelude\n#{header}public #{body}\n")
      lean(dir, "-o", "#{name}.olean", "#{name}.lean")
    end
    parts = %w[Export TermTable ModuleEntry Module].map { |n| File.read(File.join(__dir__, "#{n}.lean"), encoding: "UTF-8") }
    script = ["import Lean.CoreM", "import Visible", "import LocalProof", *parts].join("\n")
    File.write(File.join(dir, "Views.lean"), script)
    FileUtils.mkdir_p(File.join(dir, "tmp/Visible"))
    [false, true].each do |all|
      roots = [["Visible", [true, false]], ["LocalProof", [false, all]]]
      out = lean(dir, "Views.lean", "REPLAY_MODULE" => "Visible", "REPLAY_IMPORTS" => JSON.generate(roots))
      data = ModuleNodes.read_rows(File.join(dir, "tmp/Visible/modules.jsonl"))
      replay = ModuleReplay.from_export(ModuleExport.new(data, out))
      results = replay.run(compare_metadata: true)
      raise results.inspect unless results.fetch("shared").first == "checked"
      replay.verify_exports
      inside = replay.imported_environment.async_environment(module_mode: true)
      outside = inside.set_exporting(true)
      raise "wrong internal binder" unless inside.find_constant("shared").type.last(2) == %w[Q implicit]
      raise "wrong public binder" unless outside.find_constant("shared").type.last(2) == %w[P default]
      # 公式モジュールの一括出力と、実際の .olean 読み込みで同じ候補が残るか。
      edges = ["Visible", ["LocalProof", false, all, false]]
      direct = MiniLean::Olean.import_modules(edges, view: :exported, search_paths: [dir])
      raise "wrong first module" unless direct.module_name_for("shared") == "Visible"
      [[direct.find_constant("shared"), inside.find_constant("shared")],
       [direct.find_exported_constant("shared"), outside.find_constant("shared")]].each do |actual, expected|
        raise "different imported signature" unless [actual.kind, actual.type, actual.value] ==
                                                   [expected.kind, expected.type, expected.value]
      end
      puts "IMPORTBINDER #{all} #{inside.find_constant('shared').kind} #{outside.find_constant('shared').kind}"
    end
    File.write(File.join(dir, "Facade.lean"), <<~LEAN)
      module
      prelude
      public import Visible
      import all LocalProof
    LEAN
    lean(dir, "-o", "Facade.olean", "Facade.lean")
    facade = MiniLean::Olean.read(File.join(dir, "Facade.olean"))
    raise "wrong transitive binder" unless facade.find_constant("shared").type.last(2) == %w[Q implicit]
    surface = facade.find_exported_constant("shared")
    raise "private proof reexported" unless surface.kind == :axiom && surface.value.nil?
    raise "wrong transitive public binder" unless surface.type.last(2) == %w[P default]
    puts "IMPORTBINDER transitive private proof and public signature"
  end

  def compare
    Dir.mktmpdir("lean-views") { |dir| compare_views(dir) }
    lines = Dir.mktmpdir("lean-imports") { |dir| observations(dir) }
    entries = lines.grep(/^ONE /).to_h do |line|
      _, source, json = line.split(" ", 3)
      [source, JSON.parse(json)]
    end
    predicate = { "name" => "Holds", "kind" => "axiom", "levels" => [], "deps" => [],
                  "type" => ["pi", ["sort", 0], ["sort", 0]] }
    pairs = lines.grep(/^PAIR /).map do |line|
      _, a, b, json = line.split(" ", 4)
      expected = JSON.parse(json)
      rows = [["Common", predicate], [a, entries.fetch(a)], [b, entries.fetch(b)]]
      begin
        selected = ModuleReplay.merge_modules(rows).last
      rescue RuntimeError => error
        raise unless error.message == "conflicting declaration: shared"
        selected = nil
      end
      actual = selected&.except("alternatives", "exportedAlternative")
      raise "#{a} #{b}: Lean #{expected.inspect}, Ruby #{actual.inspect}" unless expected == actual
      [a, b]
    end
    raise "missing import comparisons" unless pairs == CASES.keys.permutation(2).to_a
    puts "IMPORTCONFLICT #{pairs.size} ordered pairs"
  end
end

ImportConflictsProbe.compare if $PROGRAM_NAME == __FILE__
