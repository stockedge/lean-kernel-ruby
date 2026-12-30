# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/def_eq_probe"

class DefEqTest < Minitest::Test
  def test_structure_unit_proof_and_function_eta_rules
    rows = DefEqProbe.focused_cases
    expected = {
      "DEFEQ record.eta true true" => true,
      "DEFEQ record.eta.reverse true true" => true,
      "DEFEQ record.mismatch false false" => true,
      "DEFEQ unit.values true true" => true,
      "DEFEQ proof.irrel true true" => true,
      "DEFEQ proof.alias true true" => true,
      "DEFEQ proof.differentType false false" => true,
      "DEFEQ function.eta true true" => true,
      "DEFEQ function.eta.afterBeta true true" => true,
      "DEFEQ function.eta.mismatch false false" => true
    }
    expected.each_key { |row| assert_includes rows, row }
  end
end
