# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/parameter_probe"

class ParameterTest < Minitest::Test
  include MiniLean::Terms

  def test_erased_universe_argument_must_be_the_declared_level
    k = MiniLean::Prelude.new
    field = app(lam(sort(1), const("Nat")), const("LevelTree", 0))
    ctor = pi(field, const("LevelTree", :u))
    family = [sort(1), { "LevelTree.mk" => ctor }]
    error = assert_raises(MiniLean::Error) { k.inductive({ "LevelTree" => family }, levels: [:u]) }
    assert_equal "nonuniform universe levels", error.message
    assert_raises(MiniLean::Error) { k.constant_info("LevelTree") }
  end

  def test_erased_occurrences_are_checked_before_reduction
    [false, true].each do |unsafe|
      assert ParameterProbe.hidden?(:same, unsafe)
      refute ParameterProbe.hidden?(:other, unsafe)
      refute ParameterProbe.hidden?(:beta, unsafe)
    end
  end

  def test_reduction_after_shared_parameters
    assert ParameterProbe.wrapped?(:head, 0)
    refute ParameterProbe.wrapped?(:head, 1)
    [0, 1].each do |count|
      assert ParameterProbe.wrapped?(:tail, count)
      refute ParameterProbe.wrapped?(:ctor, count)
    end
  end

  def test_constructor_parameter
    assert ParameterProbe.accepts?(false, false)
    assert ParameterProbe.accepts?(true, false)
    refute ParameterProbe.accepts?(false, true)
    refute ParameterProbe.accepts?(true, true)
  end

  def test_mutual_parameters
    assert ParameterProbe.mutual?(false)
    refute ParameterProbe.mutual?(true)
  end
end
