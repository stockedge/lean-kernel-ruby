# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require_relative "../lib/learning_repl"

class OfficialLeanVerifierTest < Minitest::Test
  include MiniLean::Terms

  def test_official_lean_checks_dependent_nat_macro_and_rejects_bad_term
    checker = MiniLean::Prelude.new
    elaborator = MiniLean::Elaborator.new(checker)
    parser = MiniLean::LeanSyntaxParser.new

    dependent = elaborator.elaborate(parser.parse("fun (A : Type) => fun (x : A) => x"))
    numeral = elaborator.elaborate(parser.parse("11"))
    macros = MiniLean::SurfaceMacros.new
    macros.register("identity", arity: 1) { |type| [:lam, "z", type, [:name, "z"]] }
    macro = elaborator.elaborate(macros.expand(parser.parse("@identity(Nat)")))
    bad = [["app", ["nat", 1], ["nat", 2]], ["const", "Nat", []]]
    names = MiniLean::Names::StructuredName
    named_binders = [names.anonymous, names.str(names.anonymous, "_"), names.num(names.anonymous, 2),
                     names.str(names.anonymous, "2"), "2", "«2»", "a..b"].map do |name|
      [lam(const("Nat"), var(0), name: name), pi(const("Nat"), const("Nat"), name: name)]
    end

    pairs = [
      { term: dependent[0], type: dependent[1] },
      { term: numeral[0], type: numeral[1] },
      { term: macro[0], type: macro[1] },
      { term: ["nat", 1, "ignored"], type: const("Nat") },
      { term: bad[0], type: bad[1] }
    ] + named_binders.map { |term, type| { term: term, type: type } }
    results = MiniLean::OfficialLeanVerifier.new.verify_many(pairs)
    skip "Lean 4.37.1 is unavailable: #{results.first.message}" if results.first.status == :unavailable
    assert_equal %i[accepted accepted accepted rejected rejected] + Array.new(named_binders.length, :accepted), results.map(&:status)
  end

  def test_missing_lean_is_reported_without_raising
    result = MiniLean::OfficialLeanVerifier.new(lean_command: "codex-no-such-lean-executable").verify(
      term: nat(0), type: const("Nat")
    )
    assert_equal :unavailable, result.status
    assert_match(/not found/, result.message)
  end

  def test_malformed_terms_are_rejected_before_starting_lean
    verifier = MiniLean::OfficialLeanVerifier.new(lean_command: "codex-no-such-lean-executable")
    wrong_arity = verifier.verify(term: ["nat", 1, "ignored"], type: const("Nat"))
    wrong_type = verifier.verify(term: ["nat", "1"], type: const("Nat"))
    extra_case_field = verifier.verify_many([{ term: nat(1), type: const("Nat"), ignored: true }]).first
    assert_equal [:rejected, :rejected, :rejected], [wrong_arity.status, wrong_type.status, extra_case_field.status]
    mixed = verifier.verify_many([{ term: ["nat", 1, "ignored"], type: const("Nat") },
                                  { term: nat(1), type: const("Nat") }])
    assert_equal %i[rejected unavailable], mixed.map(&:status)
    assert_equal :rejected, verifier.verify_many(:not_a_batch).first.status
  end

  def test_name_wire_keeps_components_and_anonymous_distinct
    verifier = MiniLean::OfficialLeanVerifier.new(lean_command: "codex-no-such-lean-executable")
    structured = MiniLean::Names::StructuredName
    assert_equal({ "components" => [] }, verifier.send(:encode_name, structured.anonymous))
    assert_equal({ "components" => [["str", "_"]] }, verifier.send(:encode_name, "_"))
    assert_equal({ "components" => [["num", 2]] }, verifier.send(:encode_name, "2"))
    assert_equal({ "components" => [["str", "2"]] }, verifier.send(:encode_name, "«2»"))
    assert_equal({ "components" => [["str", "a"], ["str", "b"]] }, verifier.send(:encode_name, "a.b"))
    assert_equal({ "components" => [["str", "a..b"]] }, verifier.send(:encode_name, "a..b"))
    literal_anon = structured.str(structured.anonymous, "[anonymous]")
    assert_equal({ "components" => [["str", "[anonymous]"]] }, verifier.send(:encode_name, literal_anon))
  end

  def test_official_lean_checks_let_terms_and_binder_scope
    verifier = MiniLean::OfficialLeanVerifier.new
    nat_type = const("Nat")
    let_identity = ["let", sort(1), nat_type, lam(var(0), var(0))]
    nested_dependent = ["pi", sort(1), ["pi", var(0), var(1)]]
    cases = [
      { term: let_identity, type: ["pi", nat_type, nat_type] },
      { term: ["let", sort(1), nat_type, ["lam", var(0), var(0)], "A", false],
        type: ["pi", nat_type, nat_type] },
      { term: nested_dependent, type: sort(2) },
      { term: lam(nat_type, var(0)), type: nat_type },
      { term: ["let", sort(1), nat_type, ["var", 1]], type: nat_type },
      { term: ["let", sort(1), nat_type, var(0), "A", "false"], type: nat_type }
    ]
    results = verifier.verify_many(cases)
    skip "Lean 4.37.1 is unavailable: #{results.first.message}" if results.first.status == :unavailable
    assert_equal %i[accepted accepted accepted rejected rejected rejected], results.map(&:status)
    assert_match(/loose variable/, results[4].message)
  end

  def test_repl_verify_command_is_opt_in_and_uses_verifier_result
    fake = Object.new
    fake.define_singleton_method(:verify) do |term:, type:|
      MiniLean::OfficialLeanVerifier::Result.new(status: :accepted, message: "confirmed")
    end
    output = StringIO.new
    repl = MiniLean::LearningRepl.new(output: output, verifier: fake)
    assert_equal [:verify, :accepted, "confirmed"], repl.process_line("#verify 4")
    assert_equal [:check, ["nat", 4], ["const", "Nat", []]], repl.process_line("#check 4")
    assert_match(/official Lean verification: accepted/, output.string)
  end
end
