# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/levels"

class LevelSubstitutionTest < Minitest::Test
  def test_instantiation_rebuilds_imax_using_replacement_positivity
    zero_rhs = MiniLean::Levels.replace_level([:imax, :u, :v], { u: :w, v: 0 })
    assert_equal 0, zero_rhs

    positive_rhs = MiniLean::Levels.replace_level([:imax, :u, :v], { u: 0, v: 1 })
    assert_equal 1, positive_rhs
  end

  def test_simultaneous_substitution_does_not_rewrite_inside_replacements
    result = MiniLean::Levels.replace_level(
      [:imax, :u, :v], { u: :v, v: [:succ, :u] }
    )

    assert_equal [:max, :v, [:succ, :u]], result
  end

  def test_substitution_keeps_successor_offsets_and_collapses_duplicate_maxima
    source = [:succ, [:succ, [:imax, :u, :v]]]
    result = MiniLean::Levels.replace_level(source, { u: :w, v: 0 })
    assert_equal 2, result

    duplicate = MiniLean::Levels.replace_level([:max, :u, 0], { u: 0 })
    assert_equal 0, duplicate
  end
end
