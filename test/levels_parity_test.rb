# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/levels"

class LevelsParityTest < Minitest::Test
  def test_cpp_level_normalization_examples
    cases = [
      [[:imax, :u, 0], 0],
      [[:imax, 0, :u], :u],
      [[:max, :u, [:succ, :u]], [:succ, :u]],
      [[:max, 1, [:succ, :u]], [:succ, :u]],
      [[:max, 1, [:max, :u, :v]], [:max, 1, [:max, :u, :v]]],
      [[:max, :v, :u], [:max, :u, :v]],
      [[:max, :"a.10", :"a.2"], [:max, :"a.2", :"a.10"]],
      [[:imax, [:max, :u, :v], :w], [:imax, [:max, :u, :v], :w]]
    ]
    cases.each do |raw, expected|
      assert MiniLean::Levels.same_tree?(expected, MiniLean::Levels.normal(raw)), raw.inspect
    end
    chain = (1..24).reduce(:"deep.0") { |level, i| [:imax, level, "deep.#{i}".to_sym] }
    assert MiniLean::Levels.same_tree?(chain, MiniLean::Levels.normal(chain))
  end

  def test_cpp_level_equivalence_examples
    assert MiniLean::Levels.equal?([:imax, :u, 0], 0)
    assert MiniLean::Levels.equal?([:max, :u, 0], :u)
    # C++ normalize keeps the raw IMax-to-Max order but sorts direct Max;
    # is_equivalent compares those normalized trees literally.
    refute MiniLean::Levels.equal?([:imax, :u, 1], [:max, :u, 1])
    refute MiniLean::Levels.equal?([:imax, :u, :v], [:max, :u, :v])
  end

  def test_cpp_level_order_examples
    assert MiniLean::Levels.leq?(0, :u)
    assert MiniLean::Levels.leq?(:u, [:max, :u, :v])
    refute MiniLean::Levels.leq?([:max, :u, :v], :u)
    assert MiniLean::Levels.leq?(1, [:succ, :u])
    assert MiniLean::Levels.leq?(:v, [:imax, :u, :v])
    refute MiniLean::Levels.leq?(:u, [:imax, :u, :v])
  end
end
