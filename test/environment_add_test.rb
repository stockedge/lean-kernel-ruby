# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/environment_add_probe"

class EnvironmentAddTest < Minitest::Test
  include MiniLean::Terms

  def test_check_flag_and_constant_info_route_have_expected_acceptance
    assert_equal [
      "ENVADD valid-checked 1", "ENVADD valid-unchecked 1",
      "ENVADD bad-type-checked 0", "ENVADD bad-type-unchecked 1",
      "ENVADD bad-body-checked 0", "ENVADD bad-body-unchecked 1",
      "ENVADD duplicate-levels-checked 0", "ENVADD duplicate-levels-unchecked 1",
      "ENVADD collision-checked 0", "ENVADD collision-unchecked 1",
      *%w[axiom definition theorem opaque quotient inductive constructor recursor].flat_map do |kind|
        ["ENVADD info-#{kind} true", "ENVADD duplicate-#{kind} true", "ENVADD replace-#{kind} true",
         "ENVADD old-metadata-#{kind} true", "ENVADD original-#{kind} true"]
      end
    ], EnvironmentAddProbe.ruby_rows
  end

  def test_unchecked_additions_leave_the_original_environment_unchanged
    env = MiniLean::Prelude.new
    original = env.constant_info("Nat").type
    info = MiniLean::Environment::ConstantInfo.new(
      name: "Nat", kind: :axiom, levels: [], type: ["sort", 1], value: nil,
      safety: :safe, details: {}
    )

    overwritten = env.add_constant_info(info)

    refute_same env, overwritten
    assert_equal original, env.constant_info("Nat").type
    assert_equal ["sort", 1], overwritten.constant_info("Nat").type
  end

  def test_direct_info_add_preserves_special_metadata_and_reinstalls_recursor_rules
    env = MiniLean::Prelude.new
    nat = const("Nat")
    nat_info = env.constant_info("Nat")
    ctor_info = env.constant_info("Nat.zero")
    rec_info = env.constant_info("Nat.rec")
    quot_info = env.constant_info("Quot")
    rec_prefix = app(const("Nat.rec", 1), lam(nat, nat), nat(0), lam(nat, lam(nat, nat(0))))
    rec_term = app(rec_prefix, const("Nat.zero"))
    quot_const = const("Quot", *quot_info.levels)

    reloaded = env.add_constant_info(rec_info)
      .add_constant_info(ctor_info)
      .add_constant_info(nat_info)
      .add_constant_info(quot_info)

    assert_equal nat(0), reloaded.whnf(rec_term)
    assert reloaded.constructor?("Nat.zero")
    assert_equal ctor_info, reloaded.find_constant("Nat.zero")
    assert_equal env.kernel_infer_type(const("Nat.zero")), reloaded.kernel_infer_type(const("Nat.zero"))
    assert_equal env.kernel_infer_type(const("Nat")), reloaded.kernel_infer_type(const("Nat"))
    assert_equal env.kernel_infer_type(quot_const), reloaded.kernel_infer_type(quot_const)
    assert_equal env.quotient_initialized?, reloaded.quotient_initialized?
  end

  def test_reimported_record_supports_projection_and_eta_in_any_order
    env = MiniLean::Prelude.new
    nat = const("Nat")
    pair = const("EnvAdd.Pair")
    family = env.add_decl_core(:inductive, families: {
      "EnvAdd.Pair" => [sort(1), { "EnvAdd.Pair.mk" => pi(nat, pi(nat, pair)) }]
    }).add_decl_core(:axiom, name: "EnvAdd.neutralPair", type: pair)
    records = %w[EnvAdd.Pair EnvAdd.Pair.mk EnvAdd.Pair.rec].map { |name| family.constant_info(name) }
    pair_value = app(const("EnvAdd.Pair.mk"), nat(7), nat(8))
    projection = proj("EnvAdd.Pair", 0, pair_value)
    motive = lam(pair, nat)
    branch = lam(nat, lam(nat, var(1)))
    eta = app(const("EnvAdd.Pair.rec", 1), motive, branch, const("EnvAdd.neutralPair"))
    expected_eta = proj("EnvAdd.Pair", 0, const("EnvAdd.neutralPair"))

    family_only = MiniLean::Prelude.new.add_constant_info(records.first)
    refute family_only.instance_variable_get(:@records).key?("EnvAdd.Pair")
    refute family_only.instance_variable_get(:@projections).key?("EnvAdd.Pair")

    [records, records.reverse].each do |order|
      imported = order.reduce(family) { |current, info| current.add_constant_info(info) }
      assert_equal nat(7), imported.whnf(projection)
      assert_equal expected_eta, imported.whnf(eta)
    end
  end

  def test_reimported_indexed_recursive_family_reduces_and_reimported_quotient_computes
    env = MiniLean::Prelude.new
    nat = const("Nat")
    ix = const("EnvAdd.Ix")
    ix_family = env.add_decl_core(:inductive, families: {
      "EnvAdd.Ix" => [pi(nat, sort(1)), {
        "EnvAdd.Ix.zero" => app(ix, nat(0)),
        "EnvAdd.Ix.step" => pi(nat, pi(app(ix, var(0)), app(ix, app(const("Nat.succ"), var(1)))) )
      }]
    })
    ix_infos = %w[EnvAdd.Ix EnvAdd.Ix.zero EnvAdd.Ix.step EnvAdd.Ix.rec].map { |name| ix_family.constant_info(name) }
    motive = lam(nat, lam(app(ix, var(0)), nat))
    zero_case = nat(0)
    step_case = lam(nat, lam(app(ix, var(0)), lam(nat, app(const("Nat.succ"), var(0)))))
    indexed_value = app(const("EnvAdd.Ix.step"), nat(0), const("EnvAdd.Ix.zero"))
    indexed_rec = app(const("EnvAdd.Ix.rec", 1), motive, zero_case, step_case, nat(0), indexed_value)

    [ix_infos, ix_infos.reverse].each do |order|
      imported = order.reduce(ix_family) { |current, info| current.add_constant_info(info) }
      assert_equal nat(1), imported.whnf(indexed_rec)
    end

    quotient_infos = %w[Quot Quot.mk Quot.lift Quot.ind].map { |name| env.constant_info(name) }
    relation = pi(nat, pi(nat, sort(0)))
    quotient_value = app(const("Quot.mk", 1), nat, relation, nat(7))
    quotient_lift = app(const("Quot.lift", 1, 1), nat, relation, nat,
                        lam(nat, var(0)), const("Nat.zero"), quotient_value)
    [quotient_infos, quotient_infos.reverse].each do |order|
      imported = order.reduce(env) { |current, info| current.add_constant_info(info) }
      assert_equal nat(7), imported.whnf(quotient_lift)
    end
  end

  def test_reimported_non_record_family_does_not_install_record_eta
    env = MiniLean::Prelude.new
    bit = const("EnvAdd.Bit")
    family = env.add_decl_core(:inductive, families: {
      "EnvAdd.Bit" => [sort(1), { "EnvAdd.off" => bit, "EnvAdd.on" => bit }]
    })
    infos = %w[EnvAdd.Bit EnvAdd.off EnvAdd.on EnvAdd.Bit.rec].map { |name| family.constant_info(name) }
    imported = infos.reverse.reduce(family) { |current, info| current.add_constant_info(info) }
    assert_equal const("EnvAdd.Bit.rec"), imported.whnf(const("EnvAdd.Bit.rec"))
    refute imported.instance_variable_get(:@records).key?("EnvAdd.Bit")
    refute imported.instance_variable_get(:@projections).key?("EnvAdd.Bit")
  end

  def test_replacing_a_reimported_record_constructor_clears_projection_and_eta_metadata
    env = MiniLean::Prelude.new
    nat = const("Nat")
    pair = const("EnvAdd.Pair")
    family = env.add_decl_core(:inductive, families: {
      "EnvAdd.Pair" => [sort(1), { "EnvAdd.Pair.mk" => pi(nat, pi(nat, pair)) }]
    }).add_decl_core(:axiom, name: "EnvAdd.neutralPair", type: pair)
    infos = %w[EnvAdd.Pair EnvAdd.Pair.mk EnvAdd.Pair.rec].map { |name| family.constant_info(name) }
    imported = infos.reduce(family) { |current, info| current.add_constant_info(info) }
    old_ctor = imported.constant_info("EnvAdd.Pair.mk")
    replacement = MiniLean::Environment::ConstantInfo.new(
      name: old_ctor.name, kind: :axiom, levels: old_ctor.levels, type: old_ctor.type,
      value: nil, safety: :safe, details: {}
    )
    stale = imported.add_constant_info(replacement)
    neutral = const("EnvAdd.neutralPair")
    eta = app(const("EnvAdd.Pair.rec", 1), lam(pair, nat), lam(nat, lam(nat, var(1))), neutral)
    projection = proj("EnvAdd.Pair", 0, app(const("EnvAdd.Pair.mk"), nat(7), nat(8)))

    refute stale.constructor?("EnvAdd.Pair.mk")
    refute stale.instance_variable_get(:@records).key?("EnvAdd.Pair")
    refute stale.instance_variable_get(:@projections).key?("EnvAdd.Pair")
    assert_equal eta, stale.whnf(eta)
    assert_raises(MiniLean::Error) { stale.kernel_infer_type(projection) }
  end

  def test_replacing_special_info_clears_stale_runtime_tables
    env = MiniLean::Prelude.new
    ctor_info = env.constant_info("Nat.zero")
    rec_info = env.constant_info("Nat.rec")
    nat = const("Nat")
    rec_prefix = app(const("Nat.rec", 1), lam(nat, nat), nat(0), lam(nat, lam(nat, nat(0))))
    rec_term = app(rec_prefix, const("Nat.zero"))
    replacement = MiniLean::Environment::ConstantInfo.new(
      name: "Nat.zero", kind: :axiom, levels: ctor_info.levels, type: ctor_info.type,
      value: nil, safety: :safe, details: { marker: :replacement }
    )
    rec_replacement = replacement.dup
    rec_replacement.name = "Nat.rec"
    rec_replacement.levels = rec_info.levels
    rec_replacement.type = rec_info.type

    branch = env.add_constant_info(ctor_info).add_constant_info(rec_info)
    no_ctor = branch.add_constant_info(replacement)
    no_rec = branch.add_constant_info(rec_replacement)

    refute no_ctor.constructor?("Nat.zero")
    assert_equal :axiom, no_ctor.find_constant("Nat.zero").kind
    assert_equal rec_term, no_rec.whnf(rec_term)
  end

  def test_replacing_inductive_and_quotient_info_removes_old_metadata
    env = MiniLean::Prelude.new
    inductive_info = env.constant_info("Nat")
    quotient_info = env.constant_info("Quot")
    branch = env.add_constant_info(inductive_info).add_constant_info(quotient_info)
    replacement = lambda do |info|
      MiniLean::Environment::ConstantInfo.new(
        name: info.name, kind: :axiom, levels: info.levels, type: info.type,
        value: nil, safety: :safe, details: { marker: :replacement }
      )
    end
    no_inductive = branch.add_constant_info(replacement.call(inductive_info))
    no_quotient = branch.add_constant_info(replacement.call(quotient_info))

    assert_equal :axiom, no_inductive.find_constant("Nat").kind
    assert_equal({ marker: :replacement }, no_inductive.find_constant("Nat").details)
    assert_equal :axiom, no_quotient.find_constant("Quot").kind
    assert_equal({ marker: :replacement }, no_quotient.find_constant("Quot").details)
    assert_equal branch.quotient_initialized?, no_quotient.quotient_initialized?
  end

  def test_direct_info_branch_does_not_affect_regular_checked_registration
    env = MiniLean::Prelude.new
    unsafe_info = MiniLean::Environment::ConstantInfo.new(
      name: "EnvAdd.BranchOnly", kind: :axiom, levels: [], type: const("Nat.zero"),
      value: nil, safety: :safe, details: {}
    )
    imported = env.add_constant_info(unsafe_info)

    assert_raises(MiniLean::Error) do
      imported.add_decl_core(:axiom, name: "EnvAdd.BadDependent", type: const("EnvAdd.BranchOnly"))
    end
    checked = env.add_decl_core(:axiom, name: "EnvAdd.BranchOnly", type: const("Nat"))

    assert_nil env.find_constant("EnvAdd.BranchOnly")
    assert_equal const("Nat"), checked.constant_info("EnvAdd.BranchOnly").type
    assert_equal const("Nat.zero"), imported.constant_info("EnvAdd.BranchOnly").type
  end
end
