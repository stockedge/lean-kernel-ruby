# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/local_context_parity_probe"

class LocalContextParityTest < Minitest::Test
  def test_local_context_kernel_results
    expected = {
      "shadowed" => [true, true, false],
      "anonymousInternal" => [true, true, true],
      "unknown" => [true, true, true],
      "letDependent" => [true, true, true],
      "letNondep" => [true, true, true],
      "dependentLet" => [true, true, true],
      "projectionLocal" => [true, true, true],
      "projectionLet" => [true, true, true],
      "projectionInvalid" => [true, true, true],
      "projectionInvalidVsValid" => [true, true, false]
    }

    assert_equal expected, LocalContextParityProbe.rows
  end
end
