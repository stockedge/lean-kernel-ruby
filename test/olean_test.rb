# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/olean_probe"

class OleanTest < Minitest::Test
  include MiniLean::Terms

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

  def test_reject_invalid_imports_before_running_lean
    assert_raises(ArgumentError) { MiniLean::Olean.import_modules(["../Other"]) }
    assert_raises(ArgumentError) do
      MiniLean::Olean.write(MiniLean::Checker.new, "Loop.olean", module_name: "Loop", imports: ["Loop"])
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
