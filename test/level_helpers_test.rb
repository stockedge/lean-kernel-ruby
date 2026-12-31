# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/level_helpers_probe"

class LevelHelpersTest < Minitest::Test
  def test_first_undefined_parameter_uses_raw_preorder_and_allowed_names
    levels = MiniLean::Levels
    assert_equal :u, levels.get_undef_param([:max, :u, :v], [])
    assert_equal :v, levels.get_undef_param([:max, :u, :v], [:u])
    assert_nil levels.get_undef_param([:max, :u, :v], %i[u v])
    assert_equal :u, levels.get_undef_param([:imax, :u, 0], [])
    assert_equal :u, levels.get_undef_param([:max, :u, :u], [])
    assert_nil levels.get_undef_param([:mvar, "hole"], [])
  end

  def test_undefined_parameter_helper_validates_without_an_allowlist
    levels = MiniLean::Levels
    assert_nil levels.get_undef_param([:max, :u, [:mvar, "hole"]], nil)
    assert_raises(MiniLean::Error) { levels.get_undef_param(-1, nil) }
    assert_raises(MiniLean::Error) { levels.get_undef_param([:mvar, nil], nil) }
    assert_raises(MiniLean::Error) { levels.get_undef_param(-1, [:u]) }
    assert_raises(MiniLean::Error) { levels.get_undef_param([:mvar, nil], [:u]) }
  end

  def test_undefined_parameter_helper_visits_shared_dags_linearly
    level = :u
    80.times { level = [:max, level, level] }
    assert_equal :u, MiniLean::Levels.get_undef_param(level, [])
    assert_nil MiniLean::Levels.get_undef_param(level, nil)
  end

  def test_explicitness_zero_normalization_and_successor_offset
    levels = MiniLean::Levels
    assert levels.is_explicit?(0)
    assert levels.is_explicit?([:succ, [:succ, 0]])
    refute levels.is_explicit?([:succ, :u])
    refute levels.is_explicit?([:max, 0, 0])
    assert levels.normalizes_to_zero?([:imax, :u, 0])
    refute levels.normalizes_to_zero?([:imax, 0, :u])
    assert_equal [:u, 2], levels.offset([:succ, [:succ, :u]])
    assert_equal [0, 3], levels.offset(3)
  end

  def test_structural_level_order_is_total_in_both_hash_modes
    levels = MiniLean::Levels
    pairs = [[:u, :v], [[:max, :u, :v], [:imax, :u, :v]], [[:succ, :u], [:max, :u, :v]]]
    pairs.each do |left, right|
      assert_equal !levels.is_lt?(right, left, use_hash: true), levels.is_lt?(left, right, use_hash: true)
      assert_equal !levels.is_lt?(right, left, use_hash: false), levels.is_lt?(left, right, use_hash: false)
    end
    nested_left = [:max, [:succ, :u], :v]
    nested_right = [:max, :v, [:succ, :u]]
    refute levels.is_lt?(nested_left, nested_right, use_hash: false)
    assert levels.is_lt?(nested_right, nested_left, use_hash: false)
    refute levels.is_lt?([:max, :u, :v], [:max, :u, :v])
  end

end
