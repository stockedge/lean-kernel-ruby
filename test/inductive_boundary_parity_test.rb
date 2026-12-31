# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/inductive_boundary_parity_probe"

class InductiveBoundaryParityTest < Minitest::Test
  def test_generated_inductive_boundary_matrix
    expected = {
      "unaryParamGood" => true,
      "indexZeroCtor" => true,
      "indexDependentCtor" => true,
      "twoParamsDependentIndex" => true,
      "missingParameter" => false,
      "wrongParameter" => false,
      "badConstructorResult" => false,
      "nestedPositive" => true,
      "nestedNegative" => false,
      "crossMutual" => true,
      "negativeOccurrence" => false,
      "recursiveOccurrenceInResultIndex" => false,
      "fieldUniverseTooLarge" => false,
      "propAllowsLargeFieldUniverse" => true,
      "imaxZeroAllowsLargeFieldUniverse" => true,
      "recursiveUniverseMismatch" => false,
      "mutualSameParameters" => true,
      "mutualParameterMismatch" => false,
      "mutualDifferentIndexCounts" => true,
      "mutualUniverseMismatch" => false,
      "universeParamGood" => true,
      "universeParamMissing" => false,
      "universeParamsDifferentResults" => false,
      "mutualEmpty" => false,
      "parameterCountTooLarge" => false,
      "ctorDomainNotType" => false
    }

    assert_equal expected, InductiveBoundaryParityProbe.rows
  end
end
