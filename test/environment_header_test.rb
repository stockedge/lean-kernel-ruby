# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class EnvironmentHeaderTest < Minitest::Test
  def test_main_module_setter_returns_a_new_environment
    env = MiniLean::Checker.new(module_names: %w[Base Dependent], main_module: "Base")

    changed = env.set_main_module("Result")

    refute_same env, changed
    assert_equal "Base", env.main_module
    assert_equal "Result", changed.main_module
    assert_equal env.module_names, changed.module_names
  end

  def test_module_index_query_uses_the_import_header_order
    env = MiniLean::Checker.new(module_names: %w[Base Dependent Result])

    assert_equal 0, env.module_index_for_module("Base")
    assert_equal 1, env.module_index_for_module("Dependent")
    assert_equal 2, env.module_index_for_module("Result")
    assert_nil env.module_index_for_module("Missing")
  end

  def test_default_main_module_is_lean_anonymous_name
    assert_equal "[anonymous]", MiniLean::Checker.new.main_module
  end

  def test_initializer_and_setter_validate_main_module_names_consistently
    env = MiniLean::Checker.new

    assert_raises(TypeError) { MiniLean::Checker.new(main_module: nil) }
    assert_raises(TypeError) { env.set_main_module(nil) }
  end
end
