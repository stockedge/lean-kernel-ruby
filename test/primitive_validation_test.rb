# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/primitive_validation_probe"

class PrimitiveValidationTest < Minitest::Test
  def test_inductive_builtin_names_match_lean_kernel_validation
    expected = {
      "nat-empty-prop" => true,
      "nat-two-ctors" => true,
      "bool-one-ctor" => true,
      "string-empty-prop" => true,
      "nat-rec-collision" => false,
      "nat-ctor-control" => true,
      "nat-ctor-collision" => false
    }
    actual = expected.to_h { |label, _| [label, PrimitiveValidationProbe.accepted?(label)] }
    assert_equal expected, actual
  end
end
