# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/binder_transformations_probe"

class BinderMetadataTest < Minitest::Test
  include MiniLean::Terms

  def test_transformations_keep_binder_names_info_and_nondep
    assert_output(/Binder metadata transformations: 7 Lean rows matched/) do
      BinderTransformationsProbe.compare
    end
  end

  def test_anonymous_binders_and_lets_remain_distinct_from_literal_underscore
    anonymous = MiniLean::Names::StructuredName.anonymous
    nat_type = const("Nat")
    anonymous_implicit = lam(nat_type, var(0), info: :implicit)
    underscore_implicit = lam(nat_type, var(0), name: "_", info: :implicit)

    assert_equal ["lam", nat_type, var(0), anonymous, "implicit"], anonymous_implicit
    assert MiniLean::Terms.expr_eqv?(anonymous_implicit, underscore_implicit)
    refute MiniLean::Terms.expr_equal?(anonymous_implicit, underscore_implicit)

    anonymous_let = bind(nat_type, nat(0), var(0), nondep: true)
    underscore_let = bind(nat_type, nat(0), var(0), name: "_", nondep: true)
    assert_equal ["let", nat_type, nat(0), var(0), anonymous, true], anonymous_let
    assert MiniLean::Terms.expr_eqv?(anonymous_let, underscore_let)
    refute MiniLean::Terms.expr_equal?(anonymous_let, underscore_let)
    refute MiniLean::Terms.expr_equal?(anonymous_let, bind(nat_type, nat(0), var(0), nondep: false))
  end

  def test_internal_recursive_context_binding_preserves_anonymous_name
    anonymous = MiniLean::Names::StructuredName.anonymous
    fvar = ["fvar", :recursive]
    context = MiniLean::Context::LocalContext.empty
      .mk_internal_local_decl(:recursive, nil, const("Nat"), binder_info: :rec)

    assert_equal ["lam", const("Nat"), var(0), anonymous, "rec"],
                 context.mk_internal_lambda([fvar], fvar)
  end
end
