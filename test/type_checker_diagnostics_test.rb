# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/type_checker_diagnostics_probe"

class TypeCheckerDiagnosticsTest < Minitest::Test
  def test_kernel_error_precedence_and_payloads_match_lean_4371
    expected = {
      "function-before-bad-argument" => true,
      "argument-after-good-function" => true,
      "pi-domain-before-body" => true,
      "lambda-domain-before-body" => true,
      "projection-subject-before-index" => true,
      "projection-shape" => true
    }
    assert_equal expected, TypeCheckerDiagnosticsProbe.compare
  end
end
