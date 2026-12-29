# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/import_graph"

class ImportGraphTest < Minitest::Test
  def setup
    @graph = MiniLean::ImportGraph.new(
      "Facade" => [["Base", true, false]],
      "Base" => [["API", true, false], ["Internal", false, false]],
      "API" => [["Types", true, false]], "Types" => [], "Internal" => []
    )
  end

  def test_late_public_path_reaches_transitive_dependencies
    roots = [["Base", false, false], ["Facade", true, false]]
    access = @graph.resolve(roots)
    assert_equal access, @graph.resolve(roots.reverse)
    assert access.fetch("Types").exported
    refute access.key?("Internal")
  end

  def test_private_all_does_not_publish_private_dependencies
    roots = [["Base", true, false], ["Base", false, true]]
    access = @graph.resolve(roots)
    assert_equal access, @graph.resolve(roots.reverse)
    assert access.fetch("Base").all
    assert access.fetch("Base").exported
    refute access.fetch("Internal").exported
    refute access.fetch("Internal").all
    refute access.fetch("API").all
  end

  def test_no_import_and_missing_module_are_distinct
    assert_empty @graph.resolve([])
    assert_raises(KeyError) { @graph.resolve([["Missing", false, false]]) }
  end
end
