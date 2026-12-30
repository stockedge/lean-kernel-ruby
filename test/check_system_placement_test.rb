# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/check_system_placement_probe"

class CheckSystemPlacementTest < Minitest::Test
  def test_loose_variables_precede_check_system_and_cancellation_precedes_heartbeat
    assert_equal({
      "loose" => [:error, 0],
      "loose-cancelled" => [:error, 0],
      "valid-cancelled" => [:interrupted, 0],
      "valid-heartbeat" => [:ok, 1],
      "valid-sort" => [:ok, 1],
      "cumulative-first" => [:ok, 1],
      "cumulative-second" => [:timeout, 1],
      "cancel-at-limit" => [:interrupted, 0]
    }, CheckSystemPlacementProbe.ruby_rows)
  end
end
