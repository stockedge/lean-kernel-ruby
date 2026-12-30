# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class InferOnlyTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Checker.new
    @type = sort(1)
    @k.declare("inferOnly.T", @type)
    @k.declare("inferOnly.U", @type)
    @k.declare("inferOnly.x", const("inferOnly.T"))
    @k.declare("inferOnly.u", const("inferOnly.U"))
    @k.declare("inferOnly.f", pi(const("inferOnly.T"), const("inferOnly.T")))
  end

  def test_application_inference_skips_argument_type_check
    application = app(const("inferOnly.f"), const("inferOnly.u"))

    assert_equal const("inferOnly.T"), @k.kernel_infer_type(application)
    assert_raises(MiniLean::Error) { @k.kernel_check(application) }
  end

  def test_infer_only_rejects_loose_variables_inside_skipped_subtrees
    invalid_application = app(const("inferOnly.f"), var(0))
    invalid_lambda = lam(var(0), var(0))
    invalid_let = bind(const("inferOnly.T"), var(0), const("inferOnly.x"))

    [invalid_application, invalid_lambda, invalid_let].each do |term|
      assert_raises(MiniLean::Error) { @k.kernel_infer_type(term) }
    end
  end

  def test_loose_variable_precheck_uses_the_supplied_context_depth
    context = [const("inferOnly.T")]

    assert_equal const("inferOnly.T"), @k.kernel_infer_type(app(const("inferOnly.f"), var(0)), context)
    assert_equal pi(var(0), var(1)), @k.kernel_infer_type(lam(var(0), var(0)), context)
    assert_equal const("inferOnly.T"),
                 @k.kernel_infer_type(bind(const("inferOnly.T"), var(0), const("inferOnly.x")), context)
  end

  def test_lambda_inference_preserves_ill_typed_domain_and_binder_annotation
    domain = nat(0)
    lambda = lam(domain, var(0), name: "arg", info: :strictImplicit)

    assert_equal pi(domain, domain, name: "arg", info: :strictImplicit), @k.kernel_infer_type(lambda)
    assert_raises(MiniLean::Error) { @k.kernel_check(lambda) }
  end

  def test_pi_inference_still_requires_each_domain_to_be_a_sort
    invalid = pi(nat(0), sort(0), name: "A", info: :implicit)

    assert_raises(MiniLean::Error) { @k.kernel_infer_type(invalid) }
  end

  def test_let_inference_skips_type_and_value_checks_but_check_does_not
    invalid_value = bind(const("inferOnly.T"), const("inferOnly.u"), const("inferOnly.x"), name: "z")
    invalid_type = bind(nat(0), nat(0), const("inferOnly.x"), name: "z")

    assert_equal const("inferOnly.T"), @k.kernel_infer_type(invalid_value)
    assert_equal const("inferOnly.T"), @k.kernel_infer_type(invalid_type)
    assert_raises(MiniLean::Error) { @k.kernel_check(invalid_value) }
    assert_raises(MiniLean::Error) { @k.kernel_check(invalid_type) }
  end

  def test_dependent_let_and_lambda_keep_the_returned_type_structure
    term = bind(sort(1), const("inferOnly.T"),
                lam(var(0), var(0), name: "arg", info: :implicit), name: "A")
    expected = bind(sort(1), const("inferOnly.T"),
                    pi(var(0), var(1), name: "arg", info: :implicit), name: "A")

    assert_equal expected, @k.kernel_infer_type(term)
  end

  def test_metadata_is_removed_from_the_returned_type
    term = ["mdata", { "tag" => "kept only on the input" },
            app(const("inferOnly.f"), const("inferOnly.u"))]

    assert_equal const("inferOnly.T"), @k.kernel_infer_type(term)
  end

  def test_infer_only_does_not_validate_universe_parameter_membership
    assert_equal sort([:succ, :unlisted]), @k.kernel_infer_type(sort(:unlisted))
    assert_raises(MiniLean::Error) { @k.declare("inferOnly.badUniverse", sort(:unlisted)) }
  end
end
