# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DependentProjectionMatrixProbe
  extend MiniLean::Terms
  module_function

  EXPECTED_ROWS = [
    "PMAT pair_outer_substitution true true",
    "PMAT pair_value true true",
    "PMAT pair_out_of_bounds rejected",
    "PMAT wrong_subject_type rejected",
    "PMAT wrong_structure_name rejected",
    "PMAT oversized_index rejected",
    "PMAT dependent_field_substitution true true",
    "PMAT prop_data_field rejected",
    "PMAT prop_proof_field true true",
    "PMAT prop_dependent_hidden_data rejected",
    "PMAT nested_recursor true",
    "PMAT mutual_recursor true"
  ].freeze

  def install_parametric_families(k)
    n = const("Nat")
    family_type = pi(sort(1), sort(1))
    k.inductive({
      "MatrixParam" => [family_type,
                        { "MatrixParam.mk" => forall(sort(1)) { |a| pi(a, app(const("MatrixParam"), a)) } }]
    }, parameters: 1)
    k.inductive({
      "MatrixPair" => [family_type,
                       { "MatrixPair.mk" => forall(sort(1)) { |a| pi(n, pi(a, app(const("MatrixPair"), a))) } }]
    }, parameters: 1)
    k.inductive({
      "MatrixDep" => [family_type,
                      { "MatrixDep.mk" => forall(sort(1)) do |a|
                          pi(a, pi(app(app(app(const("Eq", 1), a), var(0)), var(0)), app(const("MatrixDep"), a)))
                        end }]
    }, parameters: 1)
  end

  def install_prop_families(k)
    n = const("Nat")
    k.inductive({ "MatrixExists" => [sort(0), { "MatrixExists.intro" => pi(n, const("MatrixExists")) }] })
    k.inductive({ "MatrixProof" => [sort(0), {
        "MatrixProof.intro" => pi(app(app(app(const("Eq", 1), n), const("Nat.zero")), const("Nat.zero")), const("MatrixProof"))
      }] })
    k.inductive({ "MatrixDepProp" => [sort(0), {
        "MatrixDepProp.intro" => pi(n, pi(app(app(app(const("Eq", 1), n), var(0)), var(0)), const("MatrixDepProp")))
      }] })
  end

  def valid(k, label, term, expected)
    actual = k.kernel_check(term)
    exact = actual == expected
    defeq = k.kernel_is_def_eq?(actual, expected)
    "PMAT #{label} #{exact} #{defeq}"
  rescue MiniLean::Error => error
    "PMAT #{label} rejected (unexpected #{error.kind}: #{error.message})"
  end

  def rejected(k, label, subject, term)
    k.kernel_check(subject)
    begin
      k.kernel_check(term)
      "PMAT #{label} accepted"
    rescue MiniLean::Error
      "PMAT #{label} rejected"
    end
  end

  def whnf(k, label, term, expected)
    k.kernel_check(term)
    "PMAT #{label} #{k.kernel_whnf(term) == expected}"
  end

  def rows
    k = MiniLean::Prelude.new
    install_parametric_families(k)
    install_prop_families(k)
    n = const("Nat")
    z = const("Nat.zero")
    seven = nat(7)
    pair_type = app(const("MatrixPair"), var(0))
    pair_term = lam(sort(1), lam(pair_type, proj("MatrixPair", 1, var(0))))
    pair_expected = pi(sort(1), pi(app(const("MatrixPair"), var(0)), var(1)))
    pair = app(app(app(const("MatrixPair.mk"), n), z), seven)

    dep_term = lam(sort(1), lam(app(const("MatrixDep"), var(0)), proj("MatrixDep", 1, var(0))))
    field = proj("MatrixDep", 0, var(0))
    dep_expected = pi(sort(1), pi(app(const("MatrixDep"), var(0)),
      app(app(app(const("Eq", 1), var(1)), field), field)))

    exists_value = app(const("MatrixExists.intro"), seven)
    proof_field = app(app(app(const("Eq", 1), n), z), z)
    proof_value = app(const("MatrixProof.intro"), app(app(const("Eq.refl", 1), n), z))
    dep_proof = app(app(const("MatrixDepProp.intro"), seven),
                    app(app(const("Eq.refl", 1), n), seven))

    result = [
      valid(k, "pair_outer_substitution", pair_term, pair_expected),
      valid(k, "pair_value", proj("MatrixPair", 1, pair), n),
      rejected(k, "pair_out_of_bounds", pair, proj("MatrixPair", 2, pair)),
      rejected(k, "wrong_subject_type", z, proj("MatrixPair", 0, z)),
      rejected(k, "wrong_structure_name", pair, proj("MatrixParam", 0, pair)),
      rejected(k, "oversized_index", pair, proj("MatrixPair", 1 << 63, pair)),
      valid(k, "dependent_field_substitution", dep_term, dep_expected),
      rejected(k, "prop_data_field", exists_value, proj("MatrixExists", 0, exists_value)),
      valid(k, "prop_proof_field", proj("MatrixProof", 0, proof_value), proof_field),
      rejected(k, "prop_dependent_hidden_data", dep_proof, proj("MatrixDepProp", 1, dep_proof))
    ]
    result.concat(recursor_rows)
  end

  def recursor_rows
    k = MiniLean::Prelude.new
    list_tree = app(const("List", 1), const("MatrixListTree"))
    k.inductive({
      "MatrixListTree" => [sort(2), { "MatrixListTree.node" => pi(list_tree, const("MatrixListTree")) }]
    })
    tree_motive = lam(const("MatrixListTree"), const("Nat"))
    list_motive = lam(list_tree, const("Nat"))
    node_minor = lam(list_tree, lam(const("Nat"), nat(42)))
    cons_minor = lam(const("MatrixListTree"), lam(list_tree,
      lam(const("Nat"), lam(const("Nat"), const("Nat.zero")))))
    tree_major = app(const("MatrixListTree.node"), app(const("List.nil", 1), const("MatrixListTree")))
    nested = app(const("MatrixListTree.rec", 1), tree_motive, list_motive,
                 node_minor, const("Nat.zero"), cons_minor, tree_major)

    k.inductive({
      "MatrixA" => [sort(1), {
        "MatrixA.base" => const("MatrixA"),
        "MatrixA.fromB" => pi(const("MatrixB"), const("MatrixA"))
      }],
      "MatrixB" => [sort(1), {
        "MatrixB.base" => const("MatrixB"),
        "MatrixB.fromA" => pi(const("MatrixA"), const("MatrixB"))
      }]
    })
    motive_a = lam(const("MatrixA"), const("Nat"))
    motive_b = lam(const("MatrixB"), const("Nat"))
    a_from_b = lam(const("MatrixB"), lam(const("Nat"), nat(7)))
    b_from_a = lam(const("MatrixA"), lam(const("Nat"), const("Nat.zero")))
    mutual = app(const("MatrixA.rec", 1), motive_a, motive_b, const("Nat.zero"), a_from_b,
                 const("Nat.zero"), b_from_a, const("MatrixA.base"))
    [whnf(k, "nested_recursor", nested, nat(42)),
     whnf(k, "mutual_recursor", mutual, const("Nat.zero"))]
  end

  def official_rows
    output, status = Open3.capture2("lean", File.join(__dir__, "DependentProjectionMatrix.lean"))
    raise "official projection matrix failed: #{output}" unless status.success?

    output.lines.grep(/^PMAT /).map(&:strip)
  end

  def compare
    actual = rows
    unless actual == EXPECTED_ROWS
      raise "Ruby projection matrix differs from fixed expectations:\n#{actual.inspect}"
    end
    official = official_rows
    unless official == EXPECTED_ROWS
      raise "official/Ruby projection matrix differs:\nLean: #{official.inspect}\nRuby: #{actual.inspect}"
    end
    actual
  end
end

puts DependentProjectionMatrixProbe.compare if $PROGRAM_NAME == __FILE__
