# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class InductiveStuckTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @kernel = MiniLean::Prelude.new
    @nat = const("Nat")
    @nat_rec_prefix = app(
      const("Nat.rec", 1), lam(@nat, @nat), nat(0), lam(@nat, lam(@nat, nat(0)))
    )
  end

  def test_callback_receives_the_whnf_major_and_its_result_is_returned
    seen = []
    marker = ["mdata", { "stuck" => true }, const("Nat.zero")]

    callback = lambda do |major|
      seen << major
      marker
    end
    result = @kernel.inductive_is_stuck(app(@nat_rec_prefix, const("Nat.zero")), is_stuck: callback)

    assert_equal [const("Nat.zero")], seen
    assert_same marker, result
  end

  def test_local_major_and_definitionally_reduced_major_are_passed_to_callback
    @kernel.definition("majorAlias", @nat, app(const("Nat.succ"), const("Nat.zero")))
    alias_seen = []
    alias_result = @kernel.inductive_is_stuck(app(@nat_rec_prefix, const("majorAlias"))) do |major|
      alias_seen << major
      major
    end
    local_seen = []
    local_result = @kernel.assuming(@nat, name: "x") do |x|
      @kernel.inductive_is_stuck(app(@nat_rec_prefix, x)) do |major|
        local_seen << major
        major
      end
    end

    assert_equal nat(1), alias_result
    assert_equal [alias_result], alias_seen
    refute_nil local_result
    assert_equal [local_result], local_seen
  end

  def test_extra_arguments_do_not_change_major_index_or_callback_input
    seen = []
    term = app(@nat_rec_prefix, const("Nat.zero"), const("Nat.succ"), nat(0))

    result = @kernel.inductive_is_stuck(term) do |major|
      seen << major
      major
    end

    assert_equal const("Nat.zero"), result
    assert_equal [const("Nat.zero")], seen
  end

  def test_recursor_reduces_at_the_major_index_and_keeps_extra_arguments
    extra = app(const("Nat.succ"), const("Nat.zero"))
    term = app(@nat_rec_prefix, const("Nat.zero"), extra)

    assert_equal app(nat(0), extra), @kernel.whnf(term)
  end

  def test_k_rule_reduces_a_proof_alias_to_its_single_constructor
    @kernel.inductive({ "True" => [sort(0), { "True.intro" => const("True") }] })
    @kernel.declare("proofAliasTrue", const("True"), const("True.intro"))
    term = app(const("True.rec", 1), lam(const("True"), @nat), nat(0), const("proofAliasTrue"))

    assert_equal nat(0), @kernel.whnf(term)
  end

  def test_nonrecursive_structure_eta_supplies_its_field_to_the_recursor
    structure = const("ProbeStruct")
    @kernel.inductive({ "ProbeStruct" => [sort(1), { "ProbeStruct.mk" => pi(@nat, structure) }] })
    @kernel.declare("probeStruct", structure)
    term = app(const("ProbeStruct.rec", 1), lam(structure, @nat), lam(@nat, var(0)), const("probeStruct"))

    assert_equal proj("ProbeStruct", 0, const("probeStruct")), @kernel.whnf(term)
  end

  def test_missing_major_and_nonrecursor_return_nil_without_calling_callback
    called = false
    callback = ->(_major) { called = true; const("Nat.zero") }

    assert_nil @kernel.inductive_is_stuck(@nat_rec_prefix, &callback)
    assert_nil @kernel.inductive_is_stuck(app(const("Nat.add"), nat(0), nat(0)), &callback)
    refute called
  end

  def test_k_recursors_whnf_major_but_skip_the_stuck_callback
    @kernel.inductive({ "KProof" => [sort(0), { "KProof.intro" => const("KProof") }] })
    rec_type = @kernel.find_constant("KProof.rec").type
    arity = @kernel.telescope(rec_type) { |type| @kernel.whnf(type) }.first.size
    term = app(const("KProof.rec"), *Array.new(arity - 1) { nat(0) }, const("KProof.intro"))
    whnf_seen = []
    stuck_called = false

    result = @kernel.inductive_is_stuck(term, whnf: ->(major) { whnf_seen << major; const("KProof.intro") }) do |_major|
      stuck_called = true
      const("KProof.intro")
    end

    assert_nil result
    assert_equal [const("KProof.intro")], whnf_seen
    refute stuck_called
  end

  def test_callback_is_required
    assert_raises(ArgumentError) { @kernel.inductive_is_stuck(app(@nat_rec_prefix, const("Nat.zero"))) }
  end
end
