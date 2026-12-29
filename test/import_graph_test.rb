# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/import_graph"
require_relative "../tools/import_graph_probe"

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

  def test_quotient_reduction_with_an_empty_module_and_no_quot_declaration
    assert_equal ["IMPORTQUOT 0 false false false", "IMPORTQUOT 1 true false true"],
                 ImportGraphProbe.quotient_rows
  end

  def test_no_import_and_missing_module_are_distinct
    assert_empty @graph.resolve([])
    assert_raises(KeyError) { @graph.resolve([["Missing", false, false]]) }
  end

  def test_meta_import_reserves_an_index_without_exposing_declarations
    plan = @graph.plan([["Base", true, false, true]])
    assert_equal %w[Types API Internal Base], plan.names
    refute plan.access.key?("Internal")
    promoted = @graph.plan([["Base", true, false, true], ["Internal", true, false]])
    assert_equal plan.names, promoted.names
    assert promoted.access.fetch("Internal").exported
  end

  def test_later_import_all_does_not_renumber_existing_modules
    roots = [["Base", true, false], ["Base", false, true]]
    assert_equal %w[Types API Base Internal], @graph.plan(roots).names
    assert_equal %w[Types API Internal Base], @graph.plan(roots.reverse).names
  end

  def test_all_loads_the_local_ir_but_meta_also_loads_dependency_ir
    tables = {
      "Types" => [["same"], nil], "API" => [["api"], ["meta_api", "same"]],
      "Internal" => [[], ["hidden_code"]], "Base" => [["ordinary"], ["compiled", "same"]]
    }
    normal = @graph.plan([["Base", true, false]])
    assert_equal({ "same" => 0, "api" => 1, "ordinary" => 2 }, normal.extra_origins(tables))
    all = @graph.plan([["Base", true, true]])
    assert_equal({ "same" => 0, "api" => 1, "compiled" => 3 }, all.extra_origins(tables))
    meta = @graph.plan([["Base", true, false, true]])
    assert_equal({ "same" => 0, "meta_api" => 1, "hidden_code" => 2, "compiled" => 3 },
                 meta.extra_origins(tables))
    refute meta.access.key?("Internal")
  end

  def test_lean_auxiliary_indices_are_comparison_results_only
    header = <<~DATA
      MODULES ["Base"]
      ROOTS [["Base",[true,[false,true]]]]
      EDGES ["Base",[]]
      EFFECTIVE [["Base",[true,false]]]
      IMODULES ["Base"]
      IRNAMES ["Base",["public"],["compiled"]]
      IEXTRA ["compiled",0,0]
    DATA
    rows = ModuleExport.new([], header)
    assert_equal({ "compiled" => 0 }, rows.environment_options.fetch(:import_header).extras)
    wrong = header.sub('IEXTRA ["compiled",0,0]', 'IEXTRA ["compiled",1,0]')
    error = assert_raises(RuntimeError) { ModuleExport.new([], wrong) }
    assert_match(/auxiliary origin mismatch for compiled/, error.message)
    assert_raises(RuntimeError) { ModuleExport.new([], header.sub('["compiled"]', '[]')) }
  end

  def test_deep_dependency_order_uses_an_explicit_stack
    edges = 4096.times.to_h { |i| [i, i.zero? ? [] : [[i - 1, true, false]]] }
    plan = MiniLean::ImportGraph.new(edges).plan([[4095, true, false]])
    assert_equal (0...4096).to_a, plan.names
  end

  def test_module_indices_are_computed_before_comparing_the_header
    header = <<~DATA
      MODULES ["Base","Top"]
      ROOTS [["Top",[true,[false,false]]]]
      EDGES ["Top",[["Base",[true,[false,false]]]]]
      EDGES ["Base",[]]
      EFFECTIVE [["Base",[true,false]],["Top",[true,false]]]
      IMODULES ["Top","Base"]
    DATA
    error = assert_raises(RuntimeError) { ModuleExport.new([], header) }
    assert_match(/module order mismatch at 0/, error.message)
  end
end
