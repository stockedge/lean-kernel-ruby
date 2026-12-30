# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/trusted_import_probe"

class TrustedImportTest < Minitest::Test
  include MiniLean::Terms

  def test_safety_checks_direct_references_but_not_unfolding_imported_types
    assert_equal ["ACCESS unsafe false true", "ACCESS partial false true"], TrustedImportProbe.access_cases
    %i[unsafe partial].each do |safety|
      env = MiniLean::Prelude.new
      n = const("Nat")
      alias_type = env.definition("Arrow", sort(1), pi(n, n), safety: safety)
      imported = env.add_decl_without_checking(:axiom, name: "f", type: alias_type)
      result = imported.add_decl_core(:definition, name: "y", type: n, value: app(const("f"), nat(0)))
      assert_equal n, result.find_constant("y").type
      error = assert_raises(MiniLean::Error) do
        result.add_decl_core(:definition, name: "direct", type: sort(1), value: alias_type)
      end
      assert_includes error.message, safety.to_s
    end
  end

  def test_checked_declarations_return_independent_environments
    base = MiniLean::Prelude.new
    n = const("Nat")
    first = base.add_decl_core(:axiom, name: "a", type: n)
    second = first.add_decl_core(:definition, name: "d", type: n, value: const("a"))
    third = second.add_decl_core(:opaque, name: "o", type: n, value: const("d"))
    assert_nil base.find_constant("a")
    assert_nil first.find_constant("d")
    assert_nil second.find_constant("o")
    assert_equal const("a"), third.whnf(const("d"))
    assert_equal const("o"), third.whnf(const("o"))
    assert_equal const("d"), third.find_constant("o").value
    claim = app(const("Eq", 1), n, const("d"), const("a"))
    proof = app(const("Eq.refl", 1), n, const("a"))
    fourth = third.add_decl_core(:theorem, name: "t", type: claim, value: proof)
    assert_equal :theorem, fourth.find_constant("t").kind
    assert_equal proof, fourth.find_constant("t").value
    assert_nil third.find_constant("t")
  end

  def test_interruption_does_not_commit_a_partial_registration_or_diagnostics
    base = MiniLean::Prelude.new
    base.enable_diagnostics
    base.definition("Alias", sort(1), const("Nat"))
    data = { name: "a", type: const("Alias"), value: nat(0) }
    before = base.get_diagnostics
    assert_raises(MiniLean::Interrupted) do
      base.add_decl_core(:definition, **data, cancelled: -> { true })
    end
    assert_nil base.find_constant("a")
    after = base.add_decl_core(:definition, **data)
    assert_equal before, base.get_diagnostics
    assert_equal 1, after.unfold_counts.fetch("Alias")
    restored = after.set_diagnostics(before)
    assert_equal before, restored.get_diagnostics
    assert_equal :definition, restored.find_constant("a").kind
    assert_raises(FrozenError) { before.unfold_counter["Alias"] = 99 }
  end

  def test_mixed_members_do_not_register_the_first_member
    base = MiniLean::Prelude.new
    member = { name: "a", type: const("Nat"), value: nat(0), safety: :unsafe }
    [{ safety: :partial }, { levels: [:v] }].each do |change|
      other = member.merge(name: "b").merge(change)
      assert_raises(MiniLean::Error) { base.add_decl_core(:mutual, members: [member, other]) }
      assert_nil base.find_constant("a")
      assert_nil base.find_constant("b")
    end
  end

  def test_unchecked_theorem_is_confined_to_the_returned_environment
    base = MiniLean::Prelude.new
    n = const("Nat")
    claim = app(const("Eq", 1), n, nat(0), nat(1))
    proof = app(const("Eq.refl", 1), n, nat(0))
    assert_raises(MiniLean::Error) { base.theorem("invalid", claim, proof) }
    branch = base.add_decl_without_checking(:theorem, name: "invalid", type: claim, value: proof)
    assert_equal claim, branch.infer(const("invalid"))
    assert_equal proof, branch.whnf(const("invalid"))
    assert_equal proof, branch.constant_info("invalid", include_opaque: true).value
    assert_raises(MiniLean::Error) { base.infer(const("invalid")) }
    assert_raises(MiniLean::Error) { branch.check(proof, claim) }
  end

  def test_overwriting_an_opaque_declaration_does_not_preserve_its_body
    base = MiniLean::Prelude.new
    n = const("Nat")
    key = base.declare("x", n, nat(1), opaque: true)
    branch = base.add_decl_without_checking(:definition, name: "x", type: n, value: nat(2))
    assert_equal nat(2), branch.whnf(key)
    assert_equal key, base.whnf(key)
    other = branch.add_decl_without_checking(:axiom, name: "x", type: n)
    assert_nil other.constant_info("x", include_opaque: true).value
    assert_equal key, other.whnf(key)
    assert_equal nat(2), branch.whnf(key)
  end

  def test_declaration_specific_checks
    rows = TrustedImportProbe.cases
    assert_includes rows, "IMPORT duplicate false true true"
    assert_includes rows, "IMPORT empty false false false"
    assert_includes rows, "IMPORT safe false false false"
    assert_includes rows, "IMPORT inductive false false false"
    assert_includes rows, "IMPORT missingEq false false false"
  end

  def test_unchecked_overwrite_replaces_declaration_metadata_but_keeps_import_owner
    assert_equal ["OVERWRITE true true true", "OVERWRITE_METADATA true true", "OVERWRITE_PROOF true"],
                 TrustedImportProbe.overwrite_cases
  end
end
