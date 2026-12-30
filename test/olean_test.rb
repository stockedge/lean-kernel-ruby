# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/olean_probe"
require_relative "../tools/quot_import_probe"

class OleanTest < Minitest::Test
  include MiniLean::Terms

  def test_module_name_components_are_strings_even_for_numeric_file_names
    olean = MiniLean::Olean
    assert_equal ["教材", "第1.章"], olean.module_parts("«教材».«第1.章»")
    assert_equal ["教材"], olean.module_parts("教材".encode("Windows-31J"))
    assert_equal ["007"], olean.module_parts("007")
    assert_equal ["007"], olean.module_parts("«007»")
    assert_equal ["A", "B"], olean.module_parts("A.B")
    ["A.B", "007", "a»b", "~#%BB", "章.節"].each do |text|
      assert_equal [text], olean.module_parts(olean.file_module_name("#{text}.olean"))
    end
    assert_raises(ArgumentError) do
      olean.write(MiniLean::Checker.new, "Loop.olean", module_name: "Loop", imports: ["«Loop»"])
    end
  end

  def test_quoted_components_cannot_be_used_as_paths
    ["", ".A", "A.", "A..B", "A.«»", "«..»", "«../A»", "A.«a\\b»", "A.«a:b»",
     "A.aux", "COM1", "B.«NUL.txt»", "A.\nB", "«open", "a»", "«a»b", "a\0b"].each do |name|
      assert_raises(ArgumentError, name.inspect) { MiniLean::Olean.module_parts(name) }
    end
  end

  def test_importing_a_module_without_declarations_only_enables_quotient_reduction
    empty = MiniLean::Checker.new
    imported = empty.extend_environment do |branch|
      branch.send(:finalize_quotient_import, has_imports: true)
    end
    assert_equal [false, false, "Eq", "stuck", false], QuotImportProbe.observe(empty)
    assert_equal [true, false, "unchanged", "seven", false], QuotImportProbe.observe(imported)
    assert_empty imported.constant_names
    refute empty.quotient_initialized?
  end

  def test_local_declaration_with_an_imported_codegen_name_is_written
    checker = MiniLean::Checker.new(module_names: ["Tokens"])
    name = "choose._boxed"
    checker.record_extra_origin(name, 0)
    assert_nil checker.find_constant(name)
    checker.declare(name, sort(1))
    assert_equal "Tokens", checker.module_name_for(name)
    refute checker.imported_declaration?(name)
    rows = []
    MiniLean::Olean::Declarations.new(checker, local_only: true).each { |row| rows << row }
    assert_equal [["choose", "_boxed"]], rows.map { |row| row.fetch(:name) }
  end

  def test_emit_source_declarations_and_preserve_name_components
    rows = []
    MiniLean::Olean::Declarations.new(OleanProbe.example).each { |row| rows << row }
    names = rows.map { |row| row[:name] }
    assert_includes names, ["Sample", 3]
    assert_includes names, ["Sample", "3"]
    assert_includes names, ["Sample", "x.y"]
    refute_includes names, ["Sample", "Box", "rec"]
    assert_operator names.index(["Sample", "Box"]), :<, names.index(["Sample", "field"])
    assert_operator names.index(["Eq"]), :<, rows.index { |row| row[:kind] == :quotient }
    assert_equal 1, rows.count { |row| row[:kind] == :mutual }
  end

  def test_imported_constants_are_dependencies_but_not_local_rows
    checker = MiniLean::Checker.new(module_names: ["Base"])
    a = checker.declare("A", sort(1))
    checker.record_module_origin("A", 0)
    checker.declare("x", a)
    rows = []
    MiniLean::Olean::Declarations.new(checker, local_only: true).each { |row| rows << row }
    assert_equal [["x"]], rows.map { |row| row.fetch(:name) }
    assert_equal [["const", ["A"], []]], rows.first.fetch(:type)
    assert_equal "Base", checker.module_name_for("A")
    assert_nil checker.module_name_for("x")
  end

  def test_import_attributes_and_module_header_are_preserved
    imports = ["Base", ["Internal", false, true, false], ["Tools", true, false, true]]
    edges = MiniLean::Olean.import_edges(imports)
    assert_equal ["Base", true, false, false], edges.first
    env = MiniLean::Checker.new(module_names: ["Facade"], module_imports: { "Facade" => edges })
    edges.last[3] = false
    saved = env.dup.module_imports.fetch("Facade")
    assert_equal ["Internal", false, true, false], saved[1]
    assert_equal ["Tools", true, false, true], saved.last
    assert_raises(FrozenError) { saved.first[0] << "Changed" }
    assert_raises(FrozenError) { saved.last[3] = false }
  end

  def test_reject_invalid_imports_before_running_lean
    assert_raises(ArgumentError) { MiniLean::Olean.import_modules([["A", true, false]]) }
    assert_raises(ArgumentError) { MiniLean::Olean.import_modules([["A", true, 1, false]]) }
    assert_raises(ArgumentError) do
      MiniLean::Olean.write(MiniLean::Checker.new, "Loop.olean", module_name: "Loop",
                            imports: [["Loop", false, true, false]], exports: {})
    end
    assert_raises(ArgumentError) { MiniLean::Olean.import_modules(["../Other"]) }
    assert_raises(ArgumentError) do
      MiniLean::Olean.write(MiniLean::Checker.new, "Loop.olean", module_name: "Loop", imports: ["Loop"])
    end
  end

  def test_signature_row_does_not_leak_body_or_mutate_internal_declaration
    declarations = MiniLean::Olean::Declarations.new(OleanProbe.example)
    Dir.mktmpdir do |dir|
      path = File.join(dir, "public.jsonl")
      declarations.write_rows(path, "Sample.result" => :axiom, "Sample.A" => :full)
      rows = File.readlines(path).map { |line| JSON.parse(line) }
      assert_equal [%w[Sample A], %w[Sample result]], rows.map { |row| row["name"] }
      assert_equal "axiom", rows.last["kind"]
      refute rows.last.key?("value")
      declarations.write_rows(path, "Sample.result" => :full)
      assert JSON.parse(File.read(path)).key?("value")
      assert_raises(ArgumentError) { declarations.write_rows(path, "Sample.Box" => :axiom) }
      assert_raises(ArgumentError) { declarations.write_rows(path, "Absent" => :full) }
    end
  end

  def test_olean_round_trip_preserves_universe_parameter_names
    env = MiniLean::Checker.new.add_decl_core(
      :axiom, name: "Poly", levels: [:custom], type: sort(:custom)
    )
    Dir.mktmpdir do |directory|
      path = MiniLean::Olean.write(env, File.join(directory, "LevelNames.olean"),
                                   module_name: "LevelNames")
      loaded = MiniLean::Olean.read(path, view: :private, extensions: [])
      assert_equal [:custom], loaded.constant_info("Poly").levels
      assert_equal :custom, MiniLean::Levels.parameter_name(loaded.constant_info("Poly").type.fetch(1))
    end
  end

  def test_failed_install_restores_all_previous_parts
    Dir.mktmpdir do |dir|
      image = File.join(dir, "new.olean")
      target = File.join(dir, "old.olean")
      files = [target, "#{target}.server", "#{target}.private"]
      files.each { |file| File.write(file, "old #{file}") }
      File.write("#{image}.private", "new")
      assert_raises(Errno::ENOENT) { MiniLean::Olean.install_parts(image, target, split: true) }
      files.each { |file| assert_equal "old #{file}", File.read(file) }
      assert_equal "new", File.read("#{image}.private")
    end
  end

  def test_shared_terms_use_one_row_even_at_depth_2048
    table = MiniLean::Olean::Declarations.new(MiniLean::Checker.new)
    shared = 2048.times.reduce(sort(1)) { |node, _| app(node, node) }
    rows = table.send(:expression, shared)
    assert_equal 2049, rows.length
    assert_equal ["app", 2047, 2047], rows.last
  end
end
