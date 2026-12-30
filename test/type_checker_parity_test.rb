# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class TypeCheckerParityTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @nat = const("Nat")
  end

  def test_infer_type_skips_argument_checks_but_check_does_not
    @k.declare("parity.idNat", pi(@nat, @nat))
    ill_typed_application = app(const("parity.idNat"), const("True.intro"))

    assert_equal @nat, @k.kernel_infer_type(ill_typed_application)
    assert_raises(MiniLean::Error) { @k.kernel_check(ill_typed_application) }
    assert_raises(MiniLean::Error) { @k.check(ill_typed_application, @nat) }
  end

  def test_infer_type_does_not_check_universe_parameter_membership
    assert_equal sort([:succ, :unlisted]), @k.kernel_infer_type(sort(:unlisted))
    assert_raises(MiniLean::Error) { @k.declare("parity.badUniverse", sort(:unlisted)) }
  end

  def test_prop_projection_allows_proofs_but_rejects_data_for_both_modes
    @k.inductive({ "parity.ExistsN" => [sort(0), { "parity.existsN" => pi(@nat, const("parity.ExistsN")) }] })
    witness = app(const("parity.existsN"), nat(3))
    data_projection = proj("parity.ExistsN", 0, witness)
    assert_raises(MiniLean::Error) { @k.kernel_infer_type(data_projection) }
    assert_raises(MiniLean::Error) { @k.kernel_check(data_projection) }

    dep = const("parity.DepProp")
    eq = const("Eq", 1)
    dep_ctor = ["pi", @nat,
                ["pi", @nat,
                 ["pi", app(app(app(eq, @nat), var(1)), var(1)), app(dep, var(2))]]]
    @k.inductive({ "parity.DepProp" => [pi(@nat, sort(0)), { "parity.depProp" => dep_ctor }] }, parameters: 1)
    context = [app(dep, var(0)), @nat]
    proof_projection = proj("parity.DepProp", 1, var(0))
    expected = app(app(app(eq, @nat), var(1)), var(1))
    assert_equal expected, @k.kernel_infer_type(proof_projection, context)
    assert_equal expected, @k.kernel_check(proof_projection, context)
  end

  def test_independent_skipped_field_preserves_outer_debruijn_indices
    box = const("parity.Box", :u)
    ctor = forall(sort(:u)) do |element|
      pi(@nat, pi(element, app(box, element)))
    end
    @k.inductive({ "parity.Box" => [pi(sort(:u), sort([:max, 1, :u])), { "parity.box" => ctor }] },
                 parameters: 1, levels: [:u])

    # The field at index 0 is independent of field 1. The projection result is
    # still the outer type variable A, now at de Bruijn index 1 under the value.
    context = [app(box, var(0)), sort(1)]
    projection = proj("parity.Box", 1, var(0))
    assert_equal var(1), @k.kernel_infer_type(projection, context)
    assert_equal var(1), @k.kernel_check(projection, context)
  end
end
