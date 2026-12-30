# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/exception_payload_parity_probe"

class ExceptionPayloadParityTest < Minitest::Test
  def test_nested_kernel_exception_payloads
    assert_equal({
                   "nestedApp" => true,
                   "nestedLetMismatch" => true,
                   "nestedFunExpected" => true,
                   "nestedTypeExpected" => true,
                   "nestedInvalidProjection" => true
                 }, ExceptionPayloadParityProbe.rows)
  end
end
