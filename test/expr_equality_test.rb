# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/expr_equality_probe"

class ExprEqualityTest < Minitest::Test
  def test_public_expr_equality_matches_fixed_kernel_semantics
    expected = {
      "binder-name" => [true, false], "binder-info" => [true, false], "binder-body" => [false, false],
      "binder-structured-name" => [true, false],
      "pi-structured-name" => [true, false],
      "binder-short-name" => [true, false], "pi-short-name" => [true, false],
      "let-name" => [true, false], "let-nondep" => [false, false], "let-body" => [false, false],
      "let-name-six-false" => [true, false], "let-name-six-true" => [true, false],
      "let-structured-name-false" => [true, false],
      "let-short-name" => [true, false], "let-default-false" => [true, true],
      "binder-anonymous-canonical" => [true, true], "pi-anonymous-canonical" => [true, true],
      "let-anonymous-canonical" => [true, true], "mdata-same" => [true, true],
      "mdata-representation" => [true, true], "mdata-map-order" => [false, false],
      "mdata-value" => [false, false], "mdata-body" => [false, false],
      "projection-sname" => [false, false], "projection-index" => [false, false],
      "projection-subject" => [false, false], "level" => [false, false],
      "same-level" => [true, true], "const-level" => [false, false], "app-assoc" => [false, false]
    }
    actual = ExprEqualityProbe.pairs.transform_values do |left, right|
      [MiniLean::Terms.expr_eqv?(left, right), MiniLean::Terms.expr_equal?(left, right)]
    end
    assert_equal expected, actual
  end

  def test_strict_and_budgeted_equality_agree_on_canonical_binder_fields
    sort = ["sort", 0]
    value = ["nat", 1]
    body = ["var", 0]
    anonymous = MiniLean::Names::StructuredName.anonymous
    pairs = {
      let_false_omitted: [["let", sort, value, body, "x"], ["let", sort, value, body, "x", false]],
      let_anonymous: [["let", sort, value, body], ["let", sort, value, body, anonymous, false]],
      lam_anonymous: [["lam", sort, body], ["lam", sort, body, anonymous, "default"]],
      pi_anonymous: [["pi", sort, body], ["pi", sort, body, anonymous, "default"]]
    }
    pairs.each_value do |left, right|
      assert MiniLean::Terms.expr_equal?(left, right)
      assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, 100)
    end

    [
      [["let", sort, value, body], ["let", sort, value, body, "_", false]],
      [["lam", sort, body], ["lam", sort, body, "_", "default"]],
      [["pi", sort, body], ["pi", sort, body, "_", "default"]]
    ].each do |left, right|
      refute MiniLean::Terms.expr_equal?(left, right)
      assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 100)
      assert MiniLean::Terms.expr_eqv?(left, right)
      assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left, right, 100)
    end

    nested_pairs = [
      [["app", ["lam", sort, body], sort], ["app", ["lam", sort, body, "_", "default"], sort]],
      [["app", ["let", sort, value, body], sort], ["app", ["let", sort, value, body, "_", false], sort]]
    ]
    nested_pairs.each do |left, right|
      refute MiniLean::Terms.expr_equal?(left, right)
      assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 100)
      assert_equal 2, MiniLean::ExprEqualityHeartbeat.count(left, right, compare_binder_info: true)
    end

    strict_left = ["let", sort, value, body, "x"]
    strict_right = [*strict_left, false]
    assert_equal MiniLean::ExprHash.compute(strict_left), MiniLean::ExprHash.compute(strict_right)
    assert_equal MiniLean::ExprEqualityHeartbeat.count(strict_left, strict_right, compare_binder_info: true),
      MiniLean::ExprEqualityHeartbeat.count(strict_right, strict_left, compare_binder_info: true)
  end

  def test_string_and_structured_binder_names_share_only_the_same_lean_name
    structured = MiniLean::Names::StructuredName
    anonymous = structured.anonymous
    pairs = {
      nested: ["outer.inner", structured.str(structured.str(anonymous, "outer"), "inner")],
      dotted_component: ["«a.b»", structured.str(anonymous, "a.b")],
      numeric_component: ["2", structured.num(anonymous, 2)],
      numeric_text: ["«2»", structured.str(anonymous, "2")],
      underscore: ["_", structured.str(anonymous, "_")],
      anonymous: ["[anonymous]", anonymous],
      literal_anonymous: ["«[anonymous]»", structured.str(anonymous, "[anonymous]")]
    }
    sort = ["sort", 0]
    value = ["nat", 1]
    body = ["var", 0]

    pairs.each_value do |wire_name, structured_name|
      ["lam", "pi"].each do |tag|
        left = [tag, sort, body, wire_name, "default"]
        right = [tag, sort, body, structured_name, "default"]
        assert MiniLean::Terms.expr_equal?(left, right), "#{wire_name.inspect} vs #{structured_name.inspect}"
        assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, 100)
        assert MiniLean::Terms.expr_eqv?(left, right)
        assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left, right, 100)
      end

      left_let = ["let", sort, value, body, wire_name]
      right_let = ["let", sort, value, body, structured_name, false]
      assert MiniLean::Terms.expr_equal?(left_let, right_let), "let #{wire_name.inspect}"
      assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left_let, right_let, 100)
      assert MiniLean::Terms.expr_eqv?(left_let, right_let)
      assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left_let, right_let, 100)
    end

    different_names = [
      ["a.b", structured.str(anonymous, "a.b")],
      ["2", structured.str(anonymous, "2")],
      ["[anonymous]", structured.str(anonymous, "_")],
      ["«[anonymous]»", anonymous],
      ["a..b", structured.str(structured.str(anonymous, "a"), "b")],
      ["", anonymous],
      [".", anonymous],
      ["002", structured.num(anonymous, 2)],
      ["«a»", structured.str(anonymous, "a")]
    ]
    different_names.each do |wire_name, structured_name|
      left = ["lam", sort, body, wire_name, "default"]
      right = ["lam", sort, body, structured_name, "default"]
      refute MiniLean::Terms.expr_equal?(left, right)
      assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 100)
      assert MiniLean::Terms.expr_eqv?(left, right)
      assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left, right, 100)
    end

    malformed = [
      [["lam", sort, body, 1, "default"], ["lam", sort, body, 2, "default"]],
      [["let", sort, value, body, "x", "false"], ["let", sort, value, body, "x", false]]
    ]
    malformed.each do |left, right|
      refute MiniLean::Terms.expr_equal?(left, right)
      assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 100)
    end

    left_nested = ["app", ["const", "f", []], ["lam", sort, body, "x", "default"]]
    right_nested = ["app", ["const", "f", []],
                    ["lam", sort, body, structured.str(anonymous, "x"), "default"]]
    assert MiniLean::Terms.expr_equal?(left_nested, right_nested)
    assert_equal 3, MiniLean::ExprEqualityHeartbeat.count(left_nested, right_nested, compare_binder_info: true)
  end

  def test_alpha_let_keys_normalize_only_valid_names_and_nondep_defaults
    five_field = ["let", ["sort", 0], ["nat", 1], ["var", 0], "x"]
    six_false_x = [*five_field, false]
    six_false_y = [*five_field.take(4), "y", false]
    six_true_x = [*five_field.take(4), "x", true]
    six_true_y = [*five_field.take(4), "y", true]
    malformed_x = [*five_field.take(4), "x", "false"]
    malformed_y = [*five_field.take(4), "y", "false"]
    malformed_name_x = [*five_field.take(4), 0, false]
    malformed_name_y = [*five_field.take(4), 1, false]
    structured_x = MiniLean::Names::StructuredName.str(
      MiniLean::Names::StructuredName.str(MiniLean::Names::StructuredName.anonymous, "a"), "x"
    )
    structured_y = MiniLean::Names::StructuredName.str(MiniLean::Names::StructuredName.anonymous, "a.y")
    structured_let_x = [*five_field.take(4), structured_x, false]
    structured_let_y = [*five_field.take(4), structured_y, false]
    structured_pi_x = ["pi", ["sort", 0], ["var", 0], structured_x, "default"]
    structured_pi_y = ["pi", ["sort", 0], ["var", 0], structured_y, "default"]

    [MiniLean::TermIndex.new(ignore_binder_names: true)].each do |index|
      assert_equal index.id(five_field), index.id(six_false_x)
      assert_equal index.id(six_false_x), index.id(six_false_y)
      assert_equal index.id(six_true_x), index.id(six_true_y)
      refute_equal index.id(six_false_x), index.id(six_true_x)
      refute_equal index.id(malformed_x), index.id(malformed_y)
      refute_equal index.id(malformed_name_x), index.id(malformed_name_y)
      assert_equal index.id(structured_let_x), index.id(structured_let_y)
      assert_equal index.id(structured_pi_x), index.id(structured_pi_y)
    end

    packed = MiniLean::TermIndex.new(ignore_binder_names: true)
    (MiniLean::TermIndex::PACKED_SHAPE_THRESHOLD + 1).times { |i| packed.id(["threshold-seed", i]) }
    assert packed.instance_variable_get(:@packed_shape_keys)
    assert_equal packed.id(five_field), packed.id(six_false_x)
    assert_equal packed.id(six_false_x), packed.id(six_false_y)
    assert_equal packed.id(six_true_x), packed.id(six_true_y)
    refute_equal packed.id(six_false_x), packed.id(six_true_x)
    refute_equal packed.id(malformed_x), packed.id(malformed_y)
    refute_equal packed.id(malformed_name_x), packed.id(malformed_name_y)
    assert_equal packed.id(structured_let_x), packed.id(structured_let_y)
    assert_equal packed.id(structured_pi_x), packed.id(structured_pi_y)
    strict = MiniLean::TermIndex.new
    refute_equal strict.id(six_false_x), strict.id(six_false_y)

    assert MiniLean::Terms.expr_eqv?(six_false_x, six_false_y)
    refute MiniLean::Terms.expr_equal?(six_false_x, six_false_y)
    assert_equal MiniLean::Terms.structure(five_field), MiniLean::Terms.structure(six_false_x)
    assert_equal MiniLean::Terms.structure(six_false_x), MiniLean::Terms.structure(six_false_y)
    assert_equal MiniLean::Terms.structure(six_true_x), MiniLean::Terms.structure(six_true_y)
    refute_equal MiniLean::Terms.structure(six_false_x), MiniLean::Terms.structure(six_true_x)
    refute_equal MiniLean::Terms.structure(malformed_x), MiniLean::Terms.structure(malformed_y)
    refute MiniLean::Terms.expr_eqv?(six_false_x, six_true_x)
    refute MiniLean::Terms.expr_eqv?(malformed_x, malformed_y)
    refute MiniLean::Terms.expr_eqv?(malformed_name_x, malformed_name_y)
    assert MiniLean::Terms.expr_eqv?(structured_let_x, structured_let_y)
    assert MiniLean::Terms.expr_eqv?(structured_pi_x, structured_pi_y)
    strict_structured = MiniLean::TermIndex.new
    refute_equal strict_structured.id(structured_let_x), strict_structured.id(structured_let_y)
    refute_equal strict_structured.id(structured_pi_x), strict_structured.id(structured_pi_y)
  end

  def test_checker_accepts_valid_let_binder_shapes_and_structured_names
    checker = MiniLean::Prelude.new
    nat = ["const", "Nat", []]
    structured = MiniLean::Names::StructuredName.str(
      MiniLean::Names::StructuredName.str(MiniLean::Names::StructuredName.anonymous, "scope"), "x"
    )
    forms = [
      ["let", nat, ["nat", 1], ["var", 0], "x"],
      ["let", nat, ["nat", 1], ["var", 0], "x", false],
      ["let", nat, ["nat", 1], ["var", 0], "x", true],
      ["let", nat, ["nat", 1], ["var", 0], structured, false],
      ["lam", nat, ["var", 0], structured, "default"],
      ["pi", nat, nat, structured, "default"]
    ]

    forms.each { |term| assert checker.infer(term).is_a?(Array) }
  end

  def test_checker_rejects_malformed_binders_cold_and_with_warm_alpha_cache
    nat = ["const", "Nat", []]
    valid_let = ["let", nat, ["nat", 1], ["var", 0], "x", false]
    valid_lam = ["lam", nat, ["var", 0], "x", "default"]
    malformed = [
      ["let", nat, ["nat", 1], ["var", 0], 7, false],
      ["let", nat, ["nat", 1], ["var", 0], "x", "false"],
      ["let", nat, ["nat", 1], ["var", 0], "x", false, :extra],
      ["lam", nat, ["var", 0], 7, "default"],
      ["lam", nat, ["var", 0], "x", "unknown"]
    ]

    malformed.each do |bad_term|
      assert_raises(MiniLean::Error) { MiniLean::Prelude.new.infer(bad_term) }

      checker = MiniLean::Prelude.new
      checker.send(:with_comparisons) do
        assert checker.infer(bad_term.first == "lam" ? valid_lam : valid_let).is_a?(Array)
        assert_raises(MiniLean::Error) { checker.infer(bad_term) }
      end
    end
  end

  def test_comparison_cache_exposes_the_same_two_relations
    cache = MiniLean::ComparisonCache.new
    left = ["lam", ["const", "Nat", []], ["var", 0], "x", "default"]
    right = ["lam", ["const", "Nat", []], ["var", 0], "y", "implicit"]
    assert cache.expr_eqv?(left, right)
    refute cache.expr_equal?(left, right)
  end

  def test_metadata_map_order_is_semantic_but_json_object_field_order_is_not
    ordered = ["mdata", { "k" => 1, "b" => true }, ["const", "Nat", []]]
    reversed = ["mdata", { "b" => true, "k" => 1 }, ["const", "Nat", []]]
    assert MiniLean::Terms.expr_eqv?(ordered, ["mdata", [["k", 1], ["b", true]], ["const", "Nat", []]])
    refute MiniLean::Terms.expr_eqv?(ordered, reversed)
    left = ["mdata", { "k" => { "ofNat" => 1, "tag" => "v" } }, ["const", "Nat", []]]
    right = ["mdata", { "k" => { "tag" => "v", "ofNat" => 1 } }, ["const", "Nat", []]]
    assert MiniLean::Terms.expr_equal?(left, right)
    cache = MiniLean::ComparisonCache.new
    refute cache.same_syntax?(ordered, reversed)
    refute cache.expr_eqv?(ordered, reversed)
    type = ["sort", 1]
    cache.inferred_type(ordered, []) { type }
    assert_equal type, cache.cached_type(["mdata", [["k", 1], ["b", true]], ["const", "Nat", []]], [])
    assert_nil cache.cached_type(reversed, [])
  end

  def test_alpha_equivalence_is_the_type_cache_reuse_relation
    cache = MiniLean::ComparisonCache.new
    left = ["lam", ["const", "Nat", []], ["var", 0], "x", "default"]
    renamed = ["lam", ["const", "Nat", []], ["var", 0], "y", "implicit"]
    type = ["pi", ["const", "Nat", []], ["const", "Nat", []], "_", "default"]
    refute cache.expr_equal?(left, renamed)
    assert cache.expr_eqv?(left, renamed)
    cache.inferred_type(left, []) { type }
    assert_equal type, cache.cached_type(renamed, [])
  end

  def test_budgeted_results_distinguish_exhaustion_from_inequality
    left = ["lam", ["const", "Nat", []], ["var", 0], "x", "default"]
    same = ["lam", ["const", "Nat", []], ["var", 0], "x", "default"]
    different = ["lam", ["const", "Nat", []], ["var", 1], "x", "default"]

    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(left, same, 0)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, same, 3)
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, different, 3)
    assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left, [*same.take(3), "y", "implicit"], 3)
  end

  def test_hash_mismatches_decide_false_before_budget_is_charged
    left = ["app", ["const", "f", []], ["const", "A", []]]
    right = ["app", ["const", "f", []], ["const", "B", []]]
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 0)

    level_left = ["const", "C", [:u]]
    level_right = ["const", "C", [:v]]
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(level_left, level_right, 0)
  end

  def test_budgeted_string_literals_charge_utf8_bytes_without_a_node_unit
    left = ["str", +"é"]
    right = ["str", +"é"]
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(left, right, 1)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, 2)
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(["str", +"é"], ["str", +"no"], 0)
  end

  def test_budgeted_strict_equality_charges_differing_binder_names
    left = ["lam", ["sort", 0], ["var", 0], "x", "default"]
    right = ["lam", ["sort", 0], ["var", 0], "y", "default"]
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(left, right, 0)
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 4_000)
    assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left, right, 1)
  end

  def test_budgeted_comparison_memoizes_shared_pairs_and_charges_app_spines
    shared_left = ["lam", ["sort", 0], ["var", 0], "x", "default"]
    shared_right = ["lam", ["sort", 0], ["var", 0], "p", "default"]
    shared_fn = ["const", "f", []]
    shared_l = ["app", ["app", shared_fn, shared_left], shared_left]
    shared_r = ["app", ["app", shared_fn, shared_right], shared_right]

    unshared_l = ["app", ["app", shared_fn, ["lam", ["sort", 0], ["var", 0], "x", "default"]],
                  ["lam", ["sort", 0], ["var", 0], "y", "default"]]
    unshared_r = ["app", ["app", shared_fn, ["lam", ["sort", 0], ["var", 0], "p", "default"]],
                  ["lam", ["sort", 0], ["var", 0], "q", "default"]]

    # Lean's same shared function object costs no comparison at the leaf;
    # a repeated lambda pair is then skipped from the pair cache.
    assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(shared_l, shared_r, 3)
    assert_equal :exhausted, MiniLean::Terms.expr_eqv_budgeted(unshared_l, unshared_r, 3)
    assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(unshared_l, unshared_r, 4)
  end

  def test_budgeted_metadata_payload_and_default_let_name
    plain = ["let", ["sort", 0], ["nat", 1], ["var", 0]]
    named = ["let", ["sort", 0], ["nat", 1], ["var", 0], "_", false]
    refute MiniLean::Terms.expr_equal?(plain, named)
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(plain, named, 3)
    assert MiniLean::Terms.expr_eqv?(plain, named)
    assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(plain, named, 3)

    left = ["mdata", { "key" => +"abc" }, ["sort", 0]]
    right = ["mdata", { "key" => +"abc" }, ["sort", 0]]
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(left, right, 2)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, 7)

    first_diff_left = ["mdata", [["a", 1], ["b", 2]], ["sort", 0]]
    first_diff_right = ["mdata", [["z", 1], ["b", 2]], ["sort", 0]]
    # Root and first map entry suffice to decide the mismatch. The later entry
    # is never charged.
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(first_diff_left, first_diff_right, 2)

    unicode_left = ["mdata", { "k" => +"é" }, ["sort", 0]]
    unicode_right = ["mdata", { "k" => +"é" }, ["sort", 0]]
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(unicode_left, unicode_right, 3)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(unicode_left, unicode_right, 4)
  end

  def test_budgeted_serialized_data_values_and_syntax_payload_accounting
    metadata = ->(value) { ["mdata", [["key", value]], ["sort", 0]] }
    of_string = ->(value) { { "ofString" => { "v" => value } } }
    of_nat = { "ofNat" => { "v" => 1 << 80 } }
    atom = lambda do |info, value|
      { "ofSyntax" => { "v" => { "atom" => { "info" => info, "val" => value } } } }
    end
    synthetic = { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 4 } } }

    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(metadata.call(of_string.call(+"é")),
      metadata.call(of_string.call(+"é")), 3)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(metadata.call(of_string.call(+"é")),
      metadata.call(of_string.call(+"é")), 4)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(metadata.call(of_nat), metadata.call(of_nat.dup), 2)

    # `Syntax.structEq` ignores SourceInfo, but `charge_payload` still charges
    # each serialized source-info tree before comparing the Syntax values.
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(metadata.call(atom.call("none", +"é")),
      metadata.call(atom.call(synthetic, +"é")), 15)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(metadata.call(atom.call("none", +"é")),
      metadata.call(atom.call(synthetic, +"é")), 16)

    missing = { "ofSyntax" => { "v" => "missing" } }
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(metadata.call(missing), metadata.call(missing.dup), 3)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(metadata.call(missing), metadata.call(missing.dup), 4)

    # Shared expression identity bypasses the traversal and consumes no budget.
    shared_term = metadata.call(missing)
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(shared_term, shared_term, 0)

  end

  def test_exact_term_index_equality_uses_syntax_struct_eq_for_metadata
    syntax_metadata = lambda do |info, value|
      { "ofSyntax" => { "v" => { "atom" => { "info" => info, "val" => value } } } }
    end
    left = ["mdata", [["syntax", syntax_metadata.call("none", "é")]], ["sort", 0]]
    right = ["mdata", [["syntax", syntax_metadata.call(
      { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 10 }, "endPos" => { "byteIdx" => 11 } } }, "é")]], ["sort", 0]]

    assert MiniLean::Terms.expr_equal?(left, right)
    assert MiniLean::ComparisonCache.new.expr_equal?(left, right)

    changed = ["mdata", [["syntax", syntax_metadata.call("none", "茶")]], ["sort", 0]]
    refute MiniLean::Terms.expr_equal?(left, changed)

    tagged_string = ["mdata", [["value", { "ofString" => { "v" => "x" } }]], ["sort", 0]]
    arbitrary_array = ["mdata", [["value", ["ofString", "x"]]], ["sort", 0]]
    refute MiniLean::Terms.expr_equal?(tagged_string, arbitrary_array)
  end

  def test_budgeted_equality_handles_very_deep_terms_iteratively
    depth = 6_000
    left_leaf = ["const", "deep", []]
    right_leaf = ["const", "deep", []]
    left = right = nil
    depth.times do
      left_leaf = ["app", left_leaf, ["sort", 0]]
      right_leaf = ["app", right_leaf, ["sort", 0]]
    end
    left = left_leaf
    right = right_leaf

    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, depth + 1)
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(left, right, depth)
  end

  def test_budgeted_equality_handles_shared_expression_dags_without_expansion
    left = ["const", "leaf", []]
    right = ["const", "leaf", []]
    28.times do
      left = ["app", left, left]
      right = ["app", right, right]
    end

    exact_cost = 28 * 29 / 2 + 1
    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, exact_cost)
    assert_equal :exhausted, MiniLean::Terms.expr_equal_budgeted(left, right, exact_cost - 1)
  end

  def test_deep_syntax_metadata_comparison_is_iterative
    assert MiniLean::MetadataSyntax.syntax_equal?("missing".dup, "missing".dup)
    syntax = "missing"
    4_000.times do
      syntax = { "node" => { "info" => "none", "kind" => "anonymous", "args" => [syntax] } }
    end
    left = ["mdata", [["syntax", { "ofSyntax" => { "v" => syntax } }]], ["sort", 0]]
    right_syntax = "missing"
    4_000.times do
      right_syntax = { "node" => { "info" => "none", "kind" => "anonymous", "args" => [right_syntax] } }
    end
    right = ["mdata", [["syntax", { "ofSyntax" => { "v" => right_syntax } }]], ["sort", 0]]

    assert_equal :true, MiniLean::Terms.expr_equal_budgeted(left, right, 100_000)
    assert MiniLean::MetadataSyntax.syntax_equal?(syntax, right_syntax)
    assert MiniLean::Terms.expr_equal?(left, right)
  end

  def test_deep_lambda_body_traversal_is_iterative
    left = ["sort", 0]
    right = ["sort", 0]
    4_000.times do |index|
      left = ["lam", ["sort", 0], left, "x#{index}", "default"]
      right = ["lam", ["sort", 0], right, "y#{index}", "default"]
    end

    assert_equal :true, MiniLean::Terms.expr_eqv_budgeted(left, right, 4_000)
    assert_equal :false, MiniLean::Terms.expr_equal_budgeted(left, right, 4_000)
  end
end
