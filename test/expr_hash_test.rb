# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/expr_hash"
require_relative "../lib/terms"

class ExprHashTest < Minitest::Test
  include MiniLean::Terms

  def test_selected_hashes_match_the_lean_4_37_1_oracle
    assert_equal 905_531_182, MiniLean::ExprHash.compute(var(3))
    assert_equal 468_769_653, MiniLean::ExprHash.compute(const("a.b"))
    assert_equal 2_138_167_146, MiniLean::ExprHash.compute(const("Array", :u, [:imax, :u, 1]))
    assert_equal 2_431_874_512, MiniLean::ExprHash.compute(nat((1 << 65) + 123))
    assert_equal 606_734_109, MiniLean::ExprHash.compute(["str", "λ雪🙂"])
    assert_equal 125_948_886, MiniLean::ExprHash.compute(["proj", "Prod", 1, const("Prod.mk", 0, 0)])
  end

  def test_metadata_and_binder_annotations_do_not_change_the_hash
    type = const("Nat")
    body = var(0)
    plain = lam(type, body)
    annotated = ["lam", type, body, "renamed", "strictImplicit"]
    assert_equal MiniLean::ExprHash.compute(plain), MiniLean::ExprHash.compute(annotated)
    assert_equal MiniLean::ExprHash.compute(["mdata", [], nat(0)]),
                 MiniLean::ExprHash.compute(["mdata", [["k", { "ofBool" => { "v" => true } }]], nat(0)])
  end

  def test_let_nondep_is_included
    type = const("Nat")
    value = nat(3)
    body = var(0)
    refute_equal MiniLean::ExprHash.compute(bind(type, value, body)),
                  MiniLean::ExprHash.compute(bind(type, value, body, nondep: true))
  end

  def test_name_hash_distinguishes_quoted_and_numeric_components
    quoted_path = MiniLean::ExprHash.compute(const("«a.b».2"))
    quoted_string_digit = MiniLean::ExprHash.compute(const("«a.b».«2»"))
    refute_equal quoted_path, quoted_string_digit
    assert_equal 1_208_906_017, quoted_path
    assert_equal 1_432_071_907, quoted_string_digit
  end

  def test_shared_identity_memo_reuses_hashes
    child = app(const("Nat.succ"), nat(2))
    root = app(child, child)
    memo = {}.compare_by_identity
    expected = MiniLean::ExprHash.compute(root)
    assert_equal expected, MiniLean::ExprHash.compute(root, memo)
    assert memo.compare_by_identity?
    assert_equal MiniLean::ExprHash.compute(child), memo.fetch(child)
    assert_raises(ArgumentError) { MiniLean::ExprHash.compute(root, {}) }
  end
end
