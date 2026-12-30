# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/local_context_parity_probe"
require_relative "../tools/local_context_slots_probe"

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

  def test_indexed_slots_and_declaration_operations_match_lean
    assert_output(/LocalContext parity: 11 Lean rows/) { LocalContextSlotsProbe.compare! }
  end

  def test_slot_lookup_rejects_ruby_negative_indices
    context = MiniLean::Context::LocalContext.empty
    assert_raises(IndexError) { context.get_at?(-1) }
    assert_raises(IndexError) { context.get_at?(0) }
  end
end
