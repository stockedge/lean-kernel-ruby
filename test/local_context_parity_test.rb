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
    assert_output(/LocalContext parity: 17 Lean rows/) { LocalContextSlotsProbe.compare! }
  end

  def test_structured_name_components_and_legacy_names_remain_distinct
    name = MiniLean::Names::StructuredName
    dotted = name.str(name.anonymous, "a.b")
    nested = name.str(name.str(name.anonymous, "a"), "b")
    context = MiniLean::Context::LocalContext.empty
                      .mk_local_decl(:dotted, dotted, ["const", "Nat"])
                      .mk_local_decl(:legacy, "a.b", ["const", "Nat"])

    refute_equal dotted, nested
    assert_equal 0, context.find_from_user_name?(dotted).index
    assert_equal 1, context.find_from_user_name?("a.b").index
    assert_raises(ArgumentError) { name.num(name.anonymous, -1) }
    assert_raises(ArgumentError) { dotted.append_index_after(-1) }
    assert_equal dotted, name.add_macro_scope(name.str(name.anonymous, "ctx"), dotted, 2).erase_macro_scopes
    bound = MiniLean::Context::LocalContext.empty.mk_local_decl(:bound, dotted, ["const", "Nat"])
    assert_equal dotted, bound.mk_pi([:bound], ["const", "Nat"])[3]
  end

  def test_slot_lookup_rejects_ruby_negative_indices
    context = MiniLean::Context::LocalContext.empty
    assert_raises(IndexError) { context.get_at?(-1) }
    assert_raises(IndexError) { context.get_at?(0) }
  end
end
