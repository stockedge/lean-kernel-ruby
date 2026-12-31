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

    results = MiniLean::OfficialLeanVerifier.new.verify_many([
      { term: dependent[0], type: dependent[1] },
      { term: numeral[0], type: numeral[1] },
      { term: macro[0], type: macro[1] },
      { term: bad[0], type: bad[1] }
    ])
    skip "Lean 4.37.1 is unavailable: #{results.first.message}" if results.first.status == :unavailable
    assert_equal %i[accepted accepted accepted rejected], results.map(&:status)
  end

  def test_missing_lean_is_reported_without_raising
    result = MiniLean::OfficialLeanVerifier.new(lean_command: "codex-no-such-lean-executable").verify(
      term: nat(0), type: const("Nat")
    )
    assert_equal :unavailable, result.status
    assert_match(/not found/, result.message)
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
