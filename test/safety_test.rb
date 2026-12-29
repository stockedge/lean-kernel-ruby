# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/safety_probe"

class SafetyTest < Minitest::Test
  include MiniLean::Terms

  def test_unsafe_inductive_boundaries
    [false, true].each do |unsafe|
      result = SafetyProbe.family_cases(unsafe)
      assert result.fetch(:localField)
      refute result.fetch(:missingField)
      assert_equal !unsafe, result.fetch(:directField)
      assert_equal unsafe, result.fetch(:negative)
      %i[wrongResult largeField differentParam].each { |key| refute result.fetch(key) }
      %w[type ctor rec].each do |key|
        assert_equal !unsafe, result.fetch("#{key}Safe")
        assert result.fetch("#{key}Unsafe")
      end
    end
  end

  def test_failed_family_restores_safe_mode_and_releases_names
    k = MiniLean::Prelude.new
    t = const("Tree")
    n = const("Nat")
    bad = { "Tree" => [sort(1), { "leaf" => t, "wrong" => n }] }
    assert_raises(MiniLean::Error) { k.inductive(bad, unsafe: true) }
    correct = { "Tree" => [sort(1), { "leaf" => t }] }
    k.inductive(correct, unsafe: true)
    assert k.verify_signature("leaf", [], t, unsafe: true)
    assert_raises(MiniLean::Error) { k.verify_signature("leaf", [], t) }
    assert_raises(MiniLean::Error) { k.infer(t) }
    assert_equal sort(1), k.infer(n)
  end

  def test_mutual_rules
    assert_equal [:singleClosed], SafetyProbe.cases(:safe).select { |_, ok| ok }.keys
    %i[partial unsafe].each do |mode|
      result = SafetyProbe.cases(mode)
      refute result.fetch(:check)
      %i[whnf equal reverse].each { |key| assert result.fetch(key) }
      %i[single forward self conversion unsafe].each { |key| assert result.fetch(key) }
      %i[header duplicate safe].each { |key| refute result.fetch(key) }
      assert_equal mode == :partial, result.fetch(:partial)
      %i[singleClosed unsafeAxiom opaqueClosed].each { |key| assert result.fetch(key) }
      %i[opaqueType opaqueBody].each { |key| refute result.fetch(key) }
      %i[singleSelf singleRef].each { |key| assert_equal mode == :unsafe, result.fetch(key) }
    end
  end

  def test_reduction_cannot_authorize_a_safe_declaration
    %i[partial unsafe].each do |mode|
      k = MiniLean::Prelude.new
      n = const("Nat")
      fn = const("restricted")
      k.mutual({ "restricted" => [pi(n, n), lam(n, var(0))] }, safety: mode)
      call = app(fn, nat(3))
      assert_equal nat(3), k.kernel_whnf(call)
      assert k.kernel_is_def_eq?(call, nat(3))
      assert_raises(MiniLean::Error) { k.kernel_check(call) }
      assert_raises(MiniLean::Error) { k.add_decl_core(:definition, name: "safe", type: n, value: call) }
      assert_nil k.find_constant("safe")
      k.mutual({ "loop" => [n, const("loop")] }, safety: mode)
      assert_raises(MiniLean::DepthExceeded) { k.kernel_whnf(const("loop")) }
      assert_raises(MiniLean::Error) { k.kernel_check(fn) }
      assert_equal nat(3), k.kernel_whnf(call)
    end
  end

  def test_unsafe_opaque_checks_before_restricting_access
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.unsafe_axiom("secret", [], n)
    assert_raises(MiniLean::Error) { k.unsafe_opaque("hidden", [], n, const("secret")) }
    key = k.unsafe_opaque("hidden", [], n, nat(7))
    assert_raises(MiniLean::Error) { k.infer(key) }
    assert k.definition("read", n, key, safety: :unsafe)
    assert_raises(MiniLean::Error) { k.definition("readPartial", n, key, safety: :partial) }
  end

  def test_mutual_checks_closed_headers_before_registering_any_member
    k = MiniLean::Prelude.new
    error = assert_raises(MiniLean::Error) do
      k.mutual({ "bad" => [["mvar", :m], nat(0)] }, safety: :partial)
    end
    assert_equal :declHasMVars, error.kind
    assert k.declare("bad", const("Nat"), nat(0))
  end

  def test_repeated_unfolds_and_cycles
    k = MiniLean::Checker.new(lean_nat: true)
    n = const("Nat")
    k.inductive({ "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n) }] })
    id = k.definition("id", pi(n, n), lam(n, var(0)), safety: :unsafe)
    nested = 10_002.times.reduce(nat(7)) { |body, _| app(id, body) }
    assert_equal nat(7), k.kernel_whnf(nested)
    assert_raises(MiniLean::Interrupted) do
      k.with_limits(cancelled: -> { true }) { k.kernel_whnf(nested) }
    end
    loop_fn = const("again")
    k.definition("again", pi(n, n), lam(n, app(loop_fn, var(0))), safety: :unsafe)
    call = app(loop_fn, nat(7))
    assert_raises(MiniLean::DepthExceeded) { k.kernel_whnf(call) }
    assert_raises(MiniLean::DepthExceeded) { k.kernel_is_def_eq?(call, nat(8)) }
  end

  def test_recursive_unfolding_restores_environment
    k = MiniLean::Prelude.new
    k.mutual({ "Loop" => [sort(1), const("Loop")] }, safety: :partial)
    group = { "first" => [const("Nat"), nat(0)], "second" => [const("Loop"), nat(1)] }
    error = assert_raises(MiniLean::Error) { k.mutual(group, safety: :partial, delta_limit: 8) }
    assert_match(/unfolding limit/, error.message)
    group.each_key do |name|
      key = k.declare(name, const("Nat"), nat(3))
      assert_equal nat(3), k.whnf(key)
    end
    assert_raises(MiniLean::Error) { k.infer(const("Loop")) }
  end

  def test_polymorphic_partial
    k = MiniLean::Prelude.new
    identity = lambda_of(sort(:u)) { |a| lambda_of(a) { |x| x } }
    type = forall(sort(:u)) { |a| pi(a, a) }
    k.mutual({ "pid" => [type, identity] }, levels: [:u], safety: :partial)
    n = const("Nat")
    alias_type = app(const("pid", 2), sort(1), n)
    assert k.mutual({ "use" => [alias_type, nat(7)] }, safety: :partial)
    assert_raises(MiniLean::Error) { k.infer(alias_type) }
  end
end
