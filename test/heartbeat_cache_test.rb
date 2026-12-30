# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/limit_probe"

class HeartbeatCacheTest < Minitest::Test
  include MiniLean::Terms

  def test_nat_add_keeps_the_official_borrowed_type_annotation
    n = const("Nat")
    key = { "str" => { "pre" => "anonymous", "str" => "borrowed" } }
    borrowed = ["mdata", [[key, { "ofBool" => { "v" => true } }]], n]
    internal_binder = "a._@._internal._hyg.0"

    expected = pi(borrowed, pi(borrowed, n, name: internal_binder), name: internal_binder)
    assert_equal expected, MiniLean::Prelude.new.find_constant("Nat.add").type
  end

  def test_reused_projection_has_the_official_finite_boundary
    row = LimitProbe.heartbeat_cache_costs.find { |line| line.start_with?("COST cacheProjectionReuse ") }

    assert_equal "COST cacheProjectionReuse 38 ok", row
  end
end
