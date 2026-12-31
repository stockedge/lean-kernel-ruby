# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class LevelValidationTest < Minitest::Test
  def test_sort_reports_first_undefined_parameter_in_raw_tree_order
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) do
      checker.kernel_check_with_level_params(["sort", [:max, :z, :a]], [])
    end
    assert_equal "invalid reference to undefined universe level parameter 'z'", error.message
  end

  def test_declaration_sort_reports_first_bad_parameter_even_after_allowed_ones
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) do
      checker.add_decl_core(:axiom, name: "BadSort", levels: [:allowed],
                            type: ["sort", [:max, [:succ, :allowed], [:max, :z, :a]]])
    end
    assert_equal "invalid reference to undefined universe level parameter 'z'", error.message
  end

  def test_constant_universe_arguments_are_checked_in_argument_order
    checker = MiniLean::Checker.new
    checker = checker.add_decl_core(:axiom, name: "Poly", levels: %i[p q], type: ["sort", 0])

    error = assert_raises(MiniLean::Error) do
      checker.add_decl_core(:axiom, name: "Use", levels: [:allowed],
                            type: ["const", "Poly", %i[badFirst badSecond]])
    end
    assert_equal "invalid reference to undefined universe level parameter 'badFirst'", error.message
  end

  def test_universe_metavariable_error_precedes_undefined_parameter_error
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) do
      checker.add_decl_core(:axiom, name: "HasMVar", levels: [],
                            type: ["sort", [:max, :unknown, [:mvar, "hole"]]])
    end
    assert_match(/metavariable/, error.message)
    refute_match(/undefined universe level parameter/, error.message)
  end

  def test_level_shape_is_validated_even_without_an_active_parameter_list
    checker = MiniLean::Checker.new
    checker.instance_variable_set(:@params, nil)
    assert_nil checker.send(:validate_level, :u)
    assert_raises(MiniLean::Error) { checker.send(:validate_level, -1) }
    assert_raises(MiniLean::Error) { checker.send(:validate_level, [:mvar, nil]) }
  end
end
