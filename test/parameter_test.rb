# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/parameter_probe"

class ParameterTest < Minitest::Test
  include MiniLean::Terms

  def test_nested_parameter_cannot_capture_a_constructor_field
    assert ParameterProbe.nested_index?(nat(0))
    refute ParameterProbe.nested_index?(var(0))
  end

  def test_reserved_names_are_compared_by_component
    %i[header field].each do |label|
      refute ParameterProbe.reserved?("_nested", label)
      refute ParameterProbe.reserved?("_nested.X", label)
      assert ParameterProbe.reserved?("_nestedX", label)
      assert ParameterProbe.reserved?("Outer._nested.X", label)
    end
  end

  def test_reserved_projection_is_rejected_before_type_checking
    k = MiniLean::Checker.new
    field = proj("_nested.X", 0, nat(1))
    ctor = pi(field, const("Guarded"))
    error = assert_raises(MiniLean::Error) do
      k.inductive({ "Guarded" => [sort(1), { "make" => ctor }] })
    end
    assert_match(/reserved prefix/, error.message)
    assert_equal "make", error.details[:name]
    assert k.declare("Guarded", sort(1))
  end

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
