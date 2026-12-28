# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class ExtendedTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
    @add = const("Nat.add")
  end

  def reject(&block) = assert_raises(MiniLean::Error, &block)

  def computes(term, type, value)
    assert @k.check(term, type)
    assert_equal value, @k.whnf(term)
  end

  def test_polymorphism
    levels = MiniLean::Levels
    assert levels.equal?([:imax, :u, 0], 0)
    refute levels.equal?([:imax, :u, :v], [:imax, [:max, :u, :v], :v])
    refute levels.equal?([:max, :u, :v], [:imax, :u, :v])
    assert levels.leq?(:u, [:succ, :u])
    @k.polymorphic("id", [:u], forall(sort(:u)) { |a| pi(a, a) },
                   lambda_of(sort(:u)) { |a| lambda_of(a) { |x| x } })
    computes(app(const("id", 1), @n, nat(8)), @n, nat(8))
    computes(app(const("id", 2), sort(1), @n), sort(1), @n)
    reject { @k.infer(const("id")) }
    reject { @k.infer(sort(:unknown)) }
  end

  def test_quotient
    relation = app(const("Eq", 1), @n)
    q = app(const("Quot", 1), @n, relation)
    mk = app(const("Quot.mk", 1), @n, relation, nat(4))
    assert @k.check(mk, q)
    identity = lam(@n, var(0))
    respects = lam(@n, lam(@n, lam(app(relation, var(1), var(0)), var(0))))
    lift = app(const("Quot.lift", 1, 1), @n, relation, @n, identity)
    computes(app(lift, respects, mk), @n, nat(4))
    reject { @k.infer(app(lift, identity, mk)) }
    goal = app(relation, nat(0), nat(0))
    proof = app(const("Eq.refl", 1), @n, nat(0))
    ind = app(const("Quot.ind", 1), @n, relation, lam(q, goal), lam(@n, proof), mk)
    computes(ind, goal, proof)
    reject { @k.infer(app(const("Quot.ind", 1), @n, relation, lam(q, @n))) }
  end

  def test_polymorphic_list
    list = const("L", :u)
    nil_type = forall(sort(:u)) { |a| app(list, a) }
    cons = forall(sort(:u)) { |a| pi(a, pi(app(list, a), app(list, a))) }
    @k.inductive({ "L" => [pi(sort(:u), sort([:max, 1, :u])),
                            { "nil" => nil_type, "cons" => cons }] }, parameters: 1, levels: [:u])
    xs = app(const("nil", 1), @n)
    3.times { xs = app(const("cons", 1), @n, nat(9), xs) }
    t = app(const("L", 1), @n)
    step = lam(@n, lam(t, lam(@n, app(@add, var(0), nat(1)))))
    length = app(const("L.rec", 1, 1), @n, lam(t, @n), nat(0), step)
    computes(app(length, xs), @n, nat(3))
    reject { @k.infer(app(length, nat(0))) }
  end

  def test_indexed
    family = const("At")
    intro = forall(@n) { |i| app(family, i) }
    @k.inductive({ "At" => [pi(@n, sort(1)), { "at" => intro }] })
    motive = lambda_of(@n) { |i| lam(app(family, i), @n) }
    rec = app(const("At.rec", 1), motive, lam(@n, var(0)))
    value = app(const("at"), nat(7))
    computes(app(rec, nat(7), value), @n, nat(7))
    reject { @k.infer(app(rec, nat(8), value)) }
  end

  def test_mutual
    e = const("Even")
    o = const("Odd")
    @k.inductive({ "Even" => [sort(1), { "z" => e, "es" => pi(o, e) }],
                   "Odd" => [sort(1), { "os" => pi(e, o) }] })
    step = ->(t) { lam(t, lam(@n, app(@add, var(0), nat(1)))) }
    count = app(const("Even.rec", 1), lam(e, @n), lam(o, @n), nat(0), step[o], step[e])
    computes(app(count, app(const("es"), app(const("os"), const("z")))), @n, nat(2))
  end

  def test_higher_order_recursion
    tree = const("Tree")
    branches = pi(@n, tree)
    @k.inductive({ "Tree" => [sort(1), { "leaf" => tree, "node" => pi(branches, tree) }] })
    step = lam(branches, lam(pi(@n, @n), app(var(0), nat(2))))
    value = app(const("node"), lam(@n, const("leaf")))
    computes(app(const("Tree.rec", 1), lam(tree, @n), nat(42), step, value), @n, nat(42))
  end

  def test_dependent_projection_and_eta
    pair = const("Pack")
    ctor = forall(sort(1)) { |a| pi(a, pair) }
    @k.inductive({ "Pack" => [sort(2), { "pack" => ctor }] })
    p = app(const("pack"), @n, nat(8))
    computes(proj("Pack", 1, p), @n, nat(8))
    x = @k.declare("x", pair)
    rebuilt = app(const("pack"), proj("Pack", 0, x), proj("Pack", 1, x))
    assert @k.check(rebuilt, pair)
    assert @k.equal_terms?(x, rebuilt)
    reject { @k.infer(proj("Pack", 2, p)) }
    reject { @k.infer(proj("Pack", 0, nat(0))) }
  end

  def test_positivity_and_rollback
    bad = const("Bad")
    [pi(pi(bad, @n), bad), pi(sort(1), bad), @n].each do |ctor|
      reject { @k.inductive({ "Bad" => [sort(1), { "bad" => ctor }] }) }
      reject { @k.infer(bad) }
      reject { @k.infer(const("bad")) }
    end
  end

  def test_prop_restrictions
    p = const("ExistsN")
    @k.inductive({ "ExistsN" => [sort(0), { "intro" => pi(@n, p) }] })
    reject { @k.infer(proj("ExistsN", 0, app(const("intro"), nat(0)))) }
    reject { @k.infer(const("ExistsN.rec", 1)) }
    reject { @k.infer(app(const("ExistsN.rec"), lam(p, @n))) }
  end

  def test_opacity
    x = @k.declare("secret", @n, nat(1), opaque: true)
    assert_equal x, @k.whnf(x)
    reject { @k.theorem("invalid", @n, nat(1)) }
    p = app(const("Eq", 1), @n, nat(1), nat(1))
    proof = @k.theorem("ok", p, app(const("Eq.refl", 1), @n, nat(1)))
    assert_equal app(const("Eq.refl", 1), @n, nat(1)), @k.whnf(proof)
  end

  def test_literals
    assert_equal const("String"), @k.infer(string("あ"))
    { "sub" => 0, "mul" => 6, "pow" => 8, "div" => 0, "mod" => 2, "gcd" => 1,
      "land" => 2, "lor" => 3, "xor" => 1, "shiftLeft" => 16, "shiftRight" => 0 }.each do |op, n|
      computes(app(const("Nat.#{op}"), nat(2), nat(3)), @n, nat(n))
    end
    computes(app(const("Nat.ble"), nat(2), nat(3)), const("Bool"), const("Bool.true"))
  end
end
