# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/trusted_import_probe"

class TrustedImportTest < Minitest::Test
  include MiniLean::Terms

  def test_unchecked_theorem_is_confined_to_the_returned_environment
    base = MiniLean::Prelude.new
    n = const("Nat")
    claim = app(const("Eq", 1), n, nat(0), nat(1))
    proof = app(const("Eq.refl", 1), n, nat(0))
    assert_raises(MiniLean::Error) { base.theorem("invalid", claim, proof) }
    branch = base.add_decl_without_checking(:theorem, name: "invalid", type: claim, value: proof)
    assert_equal claim, branch.infer(const("invalid"))
    assert_equal const("invalid"), branch.whnf(const("invalid"))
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
end
