# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/trusted_reimport_probe"

class TrustedReimportTest < Minitest::Test
  def test_checked_replay_matches_projection_eta_indexed_recursion_and_quotient_reduction
    assert TrustedReimportProbe.compare!
  end
end
