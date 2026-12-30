# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/composed_defeq_probe"

class ComposedDefEqTest < Minitest::Test
  def test_deterministic_well_typed_matrix_covers_both_results
    rows = ComposedDefEqProbe.cases
    assert_equal 100, rows.length
    assert_equal 20, rows.count { |row| row.start_with?("COMPOSED generated-") }
    assert_equal 20, rows.count { |row| row.start_with?("COMPOSED eta-") }
    assert_equal 20, rows.count { |row| row.start_with?("COMPOSED dependent-projection-") }
    assert_equal 20, rows.count { |row| row.start_with?("COMPOSED proof-projection-") }
    assert_equal 20, rows.count { |row| row.start_with?("COMPOSED metadata-proof-") }
    assert_equal 8, rows.count { |row| row.end_with?("false") }
    assert_equal 92, rows.count { |row| row.end_with?("true") }
  end
end
