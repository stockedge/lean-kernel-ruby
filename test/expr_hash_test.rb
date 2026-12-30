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

  def test_level_hashes_match_lean_for_non_normalized_and_deep_levels
    levels = MiniLean::Levels
    hash = MiniLean::ExprHash.method(:compute_level)

    # Lean Level.hash preserves the constructor tree. Level.isEquiv may still
    # identify two differently shaped trees, so their hashes can differ.
    non_normalized_max = [:max, :u, 0]
    assert levels.equal?(non_normalized_max, :u)
    assert_equal 1_679_271_442, hash.call(non_normalized_max)
    assert_equal 2_600_233_236, hash.call(:u)

    assert levels.equal?([:max, :u, :u], :u)
    assert_equal 1_917_147_212, hash.call([:max, :u, :u])
    assert levels.equal?([:imax, :u, 0], 0)
    assert_equal 557_203_298, hash.call([:imax, :u, 0])
    # C++ normalize preserves this order in the raw IMax branch, while a
    # direct Max is sorted. Kernel is_equivalent compares those normal forms.
    refute levels.equal?([:imax, :u, 1], [:max, :u, 1])
    assert_equal [:max, :u, 1], levels.normal([:imax, :u, 1])
    assert_equal [:max, 1, :u], levels.normal([:max, :u, 1])
    assert_equal 632_509_893, hash.call([:imax, :u, 1])
    assert levels.equal?([:max, [:succ, :u], [:succ, [:succ, :u]]], [:succ, [:succ, :u]])
    assert_equal 2_306_655_840, hash.call([:max, [:succ, :u], [:succ, [:succ, :u]]])
    assert levels.equal?([:max, [:max, :u, :u], [:max, :u, :u]], :u)
    assert_equal 3_800_496_151, hash.call([:max, [:max, :u, :u], [:max, :u, :u]])

    deep = 2_000.times.reduce(0) { |level, _| [:succ, level] }
    assert_equal 1_014_294_314, hash.call(deep)
    assert levels.equal?(deep, 2_000)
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
