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

  def test_shared_terms_use_one_row_even_at_depth_2048
    table = MiniLean::Olean::Declarations.new(MiniLean::Checker.new)
    shared = 2048.times.reduce(sort(1)) { |node, _| app(node, node) }
    rows = table.send(:expression, shared)
    assert_equal 2049, rows.length
    assert_equal ["app", 2047, 2047], rows.last
  end
end
