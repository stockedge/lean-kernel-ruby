# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/safety_probe"

class SafetyTest < Minitest::Test
  include MiniLean::Terms

  def test_mutual_rules
    refute SafetyProbe.cases(:safe).values.any?
    %i[partial unsafe].each do |mode|
      result = SafetyProbe.cases(mode)
      %i[single forward self conversion unsafe].each { |key| assert result.fetch(key) }
      %i[header duplicate safe].each { |key| refute result.fetch(key) }
      assert_equal mode == :partial, result.fetch(:partial)
    end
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
