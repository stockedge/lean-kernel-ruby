# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/no_proof_irrelevance_experiment"

class NoProofIrrelevanceExperimentTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @standard = MiniLean::Checker.new
    @experiment = MiniLean::Experiments::NoProofIrrelevanceChecker.new
  end

  def declarations(checker)
    proposition = checker.declare("P", sort(0))
    [checker.declare("h1", proposition), checker.declare("h2", proposition), proposition]
  end

  def test_experiment_disables_only_proof_irrelevance_for_its_instance
    first, second, proposition = declarations(@standard)
    exp_first, exp_second, exp_proposition = declarations(@experiment)

    assert @standard.equal_terms?(first, second)
    refute @experiment.equal_terms?(exp_first, exp_second)
    assert @experiment.equal_terms?(exp_first, exp_first)
    assert @experiment.check(exp_first, exp_proposition)
    assert @experiment.check(exp_second, exp_proposition)
    assert @standard.equal_terms?(first, second)
  end

  def test_experiment_is_opt_in_and_does_not_change_checker_class
    assert_equal MiniLean::Checker, MiniLean::Checker.new.class
    assert_equal MiniLean::Experiments::NoProofIrrelevanceChecker, @experiment.class
    assert_equal MiniLean::Reduction, MiniLean::Checker.instance_method(:compare_proofs).owner
    assert_equal MiniLean::Experiments::NoProofIrrelevanceChecker,
                 MiniLean::Experiments::NoProofIrrelevanceChecker.instance_method(:compare_proofs).owner
  end
end
