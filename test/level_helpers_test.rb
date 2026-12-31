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

  def test_public_predicate_helpers_match_level_kind_semantics
    levels = MiniLean::Levels
    assert levels.is_one?(1)
    assert levels.is_one?([:succ, 0])
    refute levels.is_one?([:max, 1, 0])
    assert levels.has_param?([:imax, :u, [:succ, :v]])
    assert levels.has_param?([:imax, :u, 0]) # raw tree still contains the left parameter
    assert levels.has_mvar?([:imax, :u, [:mvar, "hole"]])
    refute levels.has_param?([:mvar, "hole"])
    assert levels.is_not_zero?([:imax, :u, [:succ, 0]])
    refute levels.is_not_zero?([:imax, :u, 0])
  end

  def test_geq_direction_and_imax_rules
    levels = MiniLean::Levels
    assert levels.is_geq?([:succ, :u], :u)
    refute levels.is_geq?(:u, [:succ, :u])
    assert levels.is_geq?([:max, :u, :v], :u)
    assert levels.is_geq?([:imax, :u, :v], :v)
    refute levels.is_geq?(:u, [:imax, :u, :v])
    assert levels.is_geq_core?(levels.normal([:max, :u, :v]), :u)
  end

  def test_update_lparams_traversal_and_callback_replacement_helpers
    levels = MiniLean::Levels
    assert_equal [:succ, :v], levels.update_succ([:succ, :u], :v)
    assert_equal :v, levels.update_max([:max, :u, :v], 0, :v)
    assert_equal %i[u v], levels.lparams_to_levels(%i[u v])

    tree = [:max, [:max, :u, :v], [:succ, :w]]
    visited = []
    levels.for_each_level(tree) do |part|
      visited << part
      !part.equal?(tree[1])
    end
    assert_equal [tree, tree[1], tree[2], :w], visited

    replaced = levels.replace_level_with([:max, :u, [:succ, :u]]) do |part|
      part == :u ? [:succ, :v] : nil
    end
    assert_equal [:succ, [:succ, :v]], replaced

    shared = [:max, :u, :u]
    visits = []
    levels.replace_level_with(shared) do |part|
      visits << part
      part == :u ? :v : nil
    end
    assert_equal [shared, :u, :u], visits
  end

end
