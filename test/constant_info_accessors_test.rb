# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class ConstantInfoAccessorsTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @env = MiniLean::Prelude.new
    @nat = const("Nat")
  end

  def test_constant_info_kind_and_safety_predicates
    expected = {
      "Nat" => [:inductive, false, false],
      "Nat.zero" => [:constructor, false, false],
      "Nat.rec" => [:recursor, false, false],
      "Nat.add" => [:definition, false, false],
      "Quot" => [:quotient, false, false]
    }
    expected.each do |name, (kind, unsafe, partial)|
      info = @env.constant_info(name)
      assert_equal kind, info.kind
      assert_equal unsafe, info.is_unsafe?
      assert_equal partial, info.is_partial?
      assert_equal info.levels.length, info.num_lparams
      assert_equal kind == :definition, info.has_value?
      assert_equal kind == :definition, info.has_reducible_value?
    end
  end

  def test_cxx_has_value_and_lean_reducible_value_keep_theorem_semantics_distinct
    proposition = app(const("Eq", 1), @nat, const("Nat.zero"), const("Nat.zero"))
    proof = app(const("Eq.refl", 1), @nat, const("Nat.zero"))
    @env.theorem("Accessor.proof", proposition, proof)
    @env = @env.add_decl_core(:opaque, name: "Accessor.opaque", type: @nat, value: const("Nat.zero"))
    @env.definition("Accessor.unsafe", @nat, const("Nat.zero"), safety: :unsafe)
    @env.definition("Accessor.partial", pi(@nat, @nat), lam(@nat, var(0)), safety: :partial)

    theorem = @env.constant_info("Accessor.proof")
    assert_nil theorem.value
    assert theorem.has_value?
    refute theorem.has_reducible_value?
    assert theorem.has_reducible_value?(allow_opaque: true)

    opaque = @env.constant_info("Accessor.opaque")
    assert_nil opaque.value
    refute opaque.has_value?
    assert opaque.has_value?(allow_opaque: true)
    refute opaque.has_reducible_value?
    assert opaque.has_reducible_value?(allow_opaque: true)

    unsafe = @env.constant_info("Accessor.unsafe")
    assert unsafe.is_unsafe?
    partial = @env.constant_info("Accessor.partial")
    refute partial.is_unsafe?
    assert partial.is_partial?
    assert partial.has_value?
  end

  def test_recursor_major_position_and_inductive_are_derived_from_metadata_and_type
    expected = {
      "Nat.rec" => [3, "Nat"],
      "List.rec" => [4, "List"],
      "Eq.rec" => [5, "Eq"]
    }
    expected.each do |name, (position, family)|
      info = @env.constant_info(name)
      assert_equal position, info.major_index, name
      assert_equal family, info.major_inductive, name
    end

    refute @env.constant_info("Nat").is_recursor?
    assert_nil @env.constant_info("Nat").major_index
    assert_nil @env.constant_info("Nat").major_inductive
  end
end
