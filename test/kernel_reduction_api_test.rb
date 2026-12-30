# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class KernelReductionApiTest < Minitest::Test
  include MiniLean::Terms

  def test_core_whnf_does_not_delta_reduce_but_full_whnf_does
    checker = MiniLean::Checker.new(lean_nat: false)
    checker.polymorphic("Nat", [], sort(1))
    nat_type = const("Nat")
    checker.definition("SortAlias", sort(2), sort(1))
    checker.definition("identity", pi(nat_type, nat_type), lam(nat_type, var(0)))

    assert_equal const("SortAlias"), checker.kernel_whnf_core(const("SortAlias"))
    assert_equal sort(1), checker.kernel_whnf(const("SortAlias"))
    call = app(const("identity"), nat(7))
    assert_equal call, checker.kernel_whnf_core(call)
    assert_equal nat(7), checker.kernel_whnf(call)
  end

  def test_unfold_definition_returns_optional_unreduced_body_and_keeps_arguments
    checker = MiniLean::Checker.new(lean_nat: false)
    checker.polymorphic("Nat", [], sort(1))
    nat_type = const("Nat")
    checker.definition("identity", pi(nat_type, nat_type), lam(nat_type, var(0)))
    checker.polymorphic("Opaque", [], nat_type, nat(4), opaque: true)
    checker.polymorphic("universeIdentity", [:u], sort([:succ, :u]), sort(:u))
    checker.polymorphic("True", [], sort(0))
    checker.polymorphic("True.intro", [], const("True"))
    checker.theorem("proofAlias", const("True"), const("True.intro"))

    assert_equal lam(nat_type, var(0)), checker.unfold_definition(const("identity"))
    assert_equal app(lam(nat_type, var(0)), nat(7)), checker.unfold_definition(app(const("identity"), nat(7)))
    assert_nil checker.unfold_definition(const("Opaque"))
    assert_nil checker.unfold_definition(nat(7))
    assert_nil checker.unfold_definition(const("universeIdentity"))
    assert_equal sort(:v), checker.unfold_definition(const("universeIdentity", :v))
    assert_equal const("True.intro"), checker.unfold_definition(const("proofAlias"))
  end

  def test_cheap_rec_and_projection_flags_only_affect_major_premise_reduction
    checker = MiniLean::Checker.new(lean_nat: false)
    checker.polymorphic("Nat", [], sort(1))
    nat_type = const("Nat")
    bit = const("Bit")
    checker.inductive({ "Bit" => [sort(1), { "off" => bit, "on" => bit }] })
    checker.definition("aliasOn", bit, const("on"))
    motive = lam(bit, nat_type)
    choose = app(const("Bit.rec", 1), motive, nat(0), nat(1))
    recursor_call = app(choose, const("aliasOn"))

    assert_equal nat(1), checker.kernel_whnf_core(recursor_call)
    assert_equal recursor_call, checker.kernel_whnf_core(recursor_call, cheap_rec: true)

    box = const("Box")
    checker.inductive({ "Box" => [sort(1), { "Box.mk" => pi(nat_type, box) }] })
    box_value = app(const("Box.mk"), nat(5))
    checker.definition("aliasBox", box, box_value)
    projection = proj("Box", 0, const("aliasBox"))
    assert_equal nat(5), checker.kernel_whnf_core(projection)
    assert_equal projection, checker.kernel_whnf_core(projection, cheap_proj: true)
  end
end
