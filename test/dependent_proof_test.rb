# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/elaboration"
require_relative "../lib/tactics"

class DependentProofTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @checker = MiniLean::Checker.new
    @goal = pi(sort(1), pi(var(0), var(1), name: "x"), name: "A")
    @verifier = MiniLean::OfficialLeanVerifier.new
  end

  def test_dependent_elaborator_and_tactic_candidates_match_official_lean
    elaborator = MiniLean::Elaborator.new(@checker)
    named = elaborator.elaborate(
      [:lam, "A", [:sort, 1], [:lam, "A", [:name, "A"], [:name, "A"]]]
    )
    let_dependent = elaborator.elaborate(
      [:lam, "A", [:sort, 1],
       [:let, "T", nil, [:name, "A"],
        [:lam, "x", [:name, "T"], [:name, "x"]]]]
    )
    identity_proof = proof_for(@goal) do
      intro("A")
      intro("x")
      assumption
    end
    shadowed_goal = pi(sort(1), pi(var(0), var(1), name: "A"), name: "A")
    shadowed_proof = proof_for(shadowed_goal) do
      intro("A")
      intro("A")
      assumption
    end

    bad_body = lam(sort(1), lam(var(0), var(1)))
    # Closed and kernel-well-typed, but its second binder ignores the dependent A domain.
    wrong_dependent_domain = lam(sort(1), lam(sort(1), var(0)))
    # This candidate has a loose bvar; the verifier's Ruby preflight rejects its scope.
    escaping_bvar = lam(sort(1), lam(var(0), var(2)))
    bad_candidates = [bad_body, wrong_dependent_domain, escaping_bvar]
    bad_candidates.each { |candidate| assert_raises(MiniLean::Error) { @checker.check(candidate, @goal) } }

    positive_candidates = [named, let_dependent, [identity_proof, @goal], [shadowed_proof, shadowed_goal]]
    positive_candidates.each { |term, type| assert @checker.check(term, type) }
    candidates = positive_candidates + bad_candidates.map { |term| [term, @goal] }
    results = @verifier.verify_many(candidates.map { |term, type| { term: term, type: type } })
    skip "official Lean 4.37.1 unavailable: #{results.first.message}" if results.first.status == :unavailable
    assert_equal %i[accepted accepted accepted accepted rejected rejected rejected], results.map(&:status)
    assert_equal "official Lean inferred a different type", results[4].message
    assert_equal "official Lean inferred a different type", results[5].message
    assert_equal "malformed case 6: loose variable index 2 at binder depth 2", results[6].message
  end

  def test_bad_dependent_candidates_are_rejected_by_the_ruby_checker
    bad_body = lam(sort(1), lam(var(0), var(1)))
    escaping_bvar = lam(sort(1), lam(var(0), var(2)))
    [bad_body, escaping_bvar].each do |candidate|
      assert_raises(MiniLean::Error) { @checker.check(candidate, @goal) }
    end
  end

  def test_tactic_solver_cannot_return_a_wrong_hypothesis_or_skip_final_check
    proof = MiniLean::Tactics::Proof.new(@checker, @goal)
    error = assert_raises(MiniLean::Error) do
      proof.run do
        intro("A")
        intro("x")
        user { |_goal| sort(0) }
      end
    end
    assert_equal :exprTypeMismatch, error.kind

    verified = MiniLean::Tactics::Proof.new(@checker, @goal)
    verified.run do
      intro("A")
      intro("x")
      assumption
    end
    verified.term[2][2] = sort(0)
    assert_raises(MiniLean::Error) { verified.verify(verifier: @verifier) }
  end

  def test_name_shadowing_uses_the_nearest_hypothesis
    goal = pi(sort(1), pi(var(0), var(1), name: "same"), name: "same")
    proof = proof_for(goal) do
      intro("same")
      intro("same")
      assumption
    end
    assert_equal lam(sort(1), lam(var(0), var(0), name: "same"), name: "same"), proof
    assert @checker.check(proof, goal)
  end

  private

  def proof_for(goal, &script)
    MiniLean::Tactics::Proof.new(@checker, goal).run(&script)
  end
end
