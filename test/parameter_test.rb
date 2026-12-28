# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/parameter_probe"

class ParameterTest < Minitest::Test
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
