# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/inductive_validation_probe"

class InductiveValidationTest < Minitest::Test
  def test_inductive_validation_examples
    expected = [
      "INDVAL positivity rejected",
      "INDVAL nested_positive ok",
      "INDVAL uniform_parameter rejected",
      "INDVAL mutual_ctor_collision duplicate:MutShared.mk",
      "INDVAL mutual_return rejected",
      "INDVAL recursor_collision duplicate:RecCollision.rec",
      "INDVAL recursive_index_occurrence rejected",
      "INDVAL recursive_index_reason arg #2 of 'IndexRecursive.mk' contains a non valid occurrence of the datatypes being declared",
      "INDVAL recursive_index_direct ok",
      "INDVAL unsafe_positivity ok"
    ]

    assert_equal expected, InductiveValidationProbe.rows
  end
end
