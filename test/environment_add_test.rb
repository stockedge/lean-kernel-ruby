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
