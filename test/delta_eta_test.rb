# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/delta_eta_probe"

class DeltaEtaTest < Minitest::Test
  def test_delta_and_eta_decision_cases
    expected = [
      "DETAETA eta-type-alias true",
      "DETAETA eta-type-alias-reverse true",
      "DETAETA eta-bad-body false",
      "DETAETA delta-height-forward false",
      "DETAETA delta-height-reverse false",
      "DETAETA delta-same-value-height true",
      "DETAETA delta-abbrev true",
      "DETAETA delta-opaque true",
      "DETAETA delta-universe-zero true",
      "DETAETA delta-universe-one true"
    ]
    assert_equal expected, DeltaEtaProbe.cases
  end
end
