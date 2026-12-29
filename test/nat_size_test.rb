# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/nat_size_probe"

class NatSizeTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new(nat_max_bytes: 16)
  end

  def test_small_limit_is_restored_after_checking_the_prelude
    kernel = MiniLean::Prelude.new(nat_max_bytes: 8)
    assert kernel.find_constant("Char.ofNat").value
    power = app(const("Nat.pow"), nat(2), nat(32))
    assert_raises(MiniLean::Error) { kernel.whnf(power) }
  end

  def test_proof_comparison_does_not_evaluate_the_recursion_argument
    assert_equal ["PROOF 0 true", "PROOF 1 false"], NatSizeProbe.proof_cases(@k)
  end

  def test_literals_and_growth
    largest = nat(2**128 - 1)
    assert_equal const("Nat"), @k.infer(largest)
    assert_raises(MiniLean::Error) { @k.infer(nat(2**128)) }
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.succ"), largest)) }
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.add"), largest, nat(1))) }
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.mul"), largest, nat(2))) }
  end

  def test_estimates_before_allocation
    assert_equal nat(4), @k.whnf(app(const("Nat.pow"), nat(2), nat(2)))
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.pow"), nat(2), nat(3))) }
    assert_equal nat(2**63), @k.whnf(app(const("Nat.shiftLeft"), nat(1), nat(63)))
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.shiftLeft"), nat(1), nat(64))) }
  end

  def test_count_and_zero_special_cases
    huge = nat(2**32)
    assert_equal nat(0), @k.whnf(app(const("Nat.shiftLeft"), nat(0), huge))
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.shiftLeft"), nat(1), huge)) }
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.pow"), nat(1), huge)) }
    assert_equal nat(1), @k.whnf(app(const("Nat.pow"), nat(0), nat(0)))
  end

  def test_environment_and_constructor_override
    previous = ENV["LEAN_NAT_MAX_SIZE"]
    ENV["LEAN_NAT_MAX_SIZE"] = "8"
    assert_raises(MiniLean::Error) { MiniLean::Prelude.new.infer(nat(2**64)) }
    assert_equal const("Nat"), MiniLean::Prelude.new(nat_max_bytes: 16).infer(nat(2**64))
    ENV["LEAN_NAT_MAX_SIZE"] = "16bytes"
    assert_equal 128 * 1024 * 1024, MiniLean::NatSize.configured_bytes
    assert_raises(MiniLean::Error) { MiniLean::Checker.new(nat_max_bytes: -1) }
  ensure
    ENV["LEAN_NAT_MAX_SIZE"] = previous
  end
end
