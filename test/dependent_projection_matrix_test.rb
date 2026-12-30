# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/dependent_projection_matrix_probe"

class DependentProjectionMatrixTest < Minitest::Test
  include MiniLean::Terms

  def test_ruby_matrix_matches_fixed_expected_results_without_lean
    assert_equal DependentProjectionMatrixProbe::EXPECTED_ROWS, DependentProjectionMatrixProbe.rows
  end

  def test_invalid_subject_is_not_treated_as_expected_projection_rejection
    checker = MiniLean::Prelude.new
    subject = const("MatrixProjectionMissingSubject")
    term = proj("MatrixPair", 0, subject)

    assert_raises(MiniLean::Error) do
      DependentProjectionMatrixProbe.rejected(checker, "invalid_subject_control", subject, term)
    end
  end
end
