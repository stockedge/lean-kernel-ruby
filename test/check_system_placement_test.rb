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

  def test_definitional_equality_binder_and_metadata_check_thresholds
    rows = CheckSystemPlacementProbe.ruby_defeq_rows
    assert_equal :true, rows.fetch("alpha-1")
    assert_equal :true, rows.fetch("alpha-2")
    assert_equal :true, rows.fetch("nested-alpha-1")
    assert_equal :true, rows.fetch("nested-alpha-2")
    assert_equal :timeout, rows.fetch("beta-equivalent-9")
    assert_equal :true, rows.fetch("beta-equivalent-10")
    assert_equal :true, rows.fetch("domain-alpha-1")
    assert_equal :true, rows.fetch("domain-alpha-4")
    assert_equal :timeout, rows.fetch("mixed-lam-pi-14")
    assert_equal :false, rows.fetch("mixed-lam-pi-15")
    assert_equal :timeout, rows.fetch("mdata-1")
    assert_equal :true, rows.fetch("mdata-2")
  end

  def test_infer_and_full_check_account_metadata_and_dependent_projections
    infer = CheckSystemPlacementProbe.ruby_type_rows(:infer)
    assert_equal :timeout, infer.fetch("metadata-sort-1")
    assert_equal :ok, infer.fetch("metadata-sort-2")
    assert_equal :timeout, infer.fetch("metadata-application-2")
    assert_equal :ok, infer.fetch("metadata-application-3")
    assert_equal :timeout, infer.fetch("dependent-proof-projection-6")
    assert_equal :ok, infer.fetch("dependent-proof-projection-7")
    assert_equal :timeout, infer.fetch("metadata-dependent-projection-7")
    assert_equal :ok, infer.fetch("metadata-dependent-projection-8")

    check = CheckSystemPlacementProbe.ruby_type_rows(:check)
    assert_equal :timeout, check.fetch("metadata-application-4")
    assert_equal :ok, check.fetch("metadata-application-5")
    assert_equal :timeout, check.fetch("dependent-proof-projection-43")
    assert_equal :ok, check.fetch("dependent-proof-projection-44")
    assert_equal :timeout, check.fetch("metadata-dependent-projection-44")
    assert_equal :ok, check.fetch("metadata-dependent-projection-45")
  end

  def test_defeq_accounts_dependent_projection_and_metadata_costs
    rows = CheckSystemPlacementProbe.ruby_defeq_rows
    assert_equal :timeout, rows.fetch("dependent-projection-value-16")
    assert_equal :true, rows.fetch("dependent-projection-value-17")
    assert_equal :timeout, rows.fetch("dependent-projection-proof-46")
    assert_equal :true, rows.fetch("dependent-projection-proof-47")
    assert_equal :timeout, rows.fetch("metadata-dependent-projection-47")
    assert_equal :true, rows.fetch("metadata-dependent-projection-48")
  end

  def test_whnf_fast_paths_skip_system_checks_and_recursor_callbacks_consume_them
    assert_equal({
      "sort-cancelled" => [:ok, 0],
      "literal-cancelled" => [:ok, 0],
      "constant-cancelled" => [:interrupted, 0],
      "constant-limit-1" => [:ok, 1]
    }, CheckSystemPlacementProbe.ruby_whnf_rows)
    rows = CheckSystemPlacementProbe.ruby_recursor_rows
    assert_equal :timeout, rows.fetch("nat-rec-raw-6")
    assert_equal :ok, rows.fetch("nat-rec-raw-7")
    assert_equal :timeout, rows.fetch("nat-rec-ctor-7")
    assert_equal :ok, rows.fetch("nat-rec-ctor-8")
  end
end
