# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class MutualContainerTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    e = const("EvenBag")
    o = const("OddBag")
    kind = pi(sort(1), sort(1))
    nil_type = forall(sort(1)) { |a| app(e, a) }
    push_e = forall(sort(1)) { |a| pi(a, pi(app(o, a), app(e, a))) }
    push_o = forall(sort(1)) { |a| pi(a, pi(app(e, a), app(o, a))) }
    group = { "EvenBag" => [kind, { "EvenBag.nil" => nil_type, "EvenBag.push" => push_e }],
              "OddBag" => [kind, { "OddBag.push" => push_o }] }
    @k.inductive(group, parameters: 1)
    @tree = const("Grove")
    @even = app(e, @tree)
    @odd = app(o, @tree)
  end

  def test_odd_first_and_repeated
    ctors = { "tip" => @tree, "fork" => pi(@odd, @tree), "more" => pi(@even, @tree) }
    @k.nested_inductive("Grove", sort(1), ctors)
    n = const("Nat")
    branch = ->(type) { lam(type, lam(n, var(0))) }
    step = lambda do |tail|
      lam(@tree, lam(tail, lam(n, lam(n, app(const("Nat.add"), var(1), var(0))))))
    end
    prefix = [lam(@tree, n), lam(@even, n), lam(@odd, n), nat(1), branch[@odd], branch[@even],
              nat(0), step[@odd], step[@even]]
    even = app(const("Grove.rec_1", 1), *prefix)
    odd = app(const("Grove.rec_2", 1), *prefix)
    assert @k.check(even, pi(@even, n))
    assert @k.check(odd, pi(@odd, n))
    assert_raises(MiniLean::Error) { @k.infer(const("Grove.rec_3", 1)) }
    xs = app(const("EvenBag.nil"), @tree)
    assert_raises(MiniLean::Error) { @k.infer(app(odd, xs)) }
    4.times do |i|
      rec, push = i.even? ? [even, "OddBag.push"] : [odd, "EvenBag.push"]
      assert @k.check(app(rec, xs), n)
      assert_equal nat(i), @k.whnf(app(rec, xs))
      xs = app(const(push), @tree, const("tip"), xs)
    end
  end

  def test_negative_container_rolls_back
    bad = pi(pi(@odd, const("Nat")), @tree)
    assert_raises(MiniLean::Error) do
      @k.nested_inductive("Grove", sort(1), { "bad" => bad })
    end
    assert_raises(MiniLean::Error) { @k.infer(@tree) }
    @k.nested_inductive("Grove", sort(1), { "tip" => @tree, "fork" => pi(@odd, @tree) })
    assert @k.check(const("tip"), @tree)
  end
end
