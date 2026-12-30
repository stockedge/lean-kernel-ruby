# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class OfficialDiagnosticsTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @nat = const("Nat")
  end

  def test_official_message_is_separate_from_legacy_message
    error = assert_raises(MiniLean::Error) { @k.kernel_check(const("Absent")) }

    assert_equal "unknown: Absent", error.message
    assert_equal "(kernel) unknown constant 'Absent'", error.official_message
    assert_equal "Absent", error.kernel_arguments.last
  end

  def test_application_mismatch_uses_official_type_order_and_format
    error = assert_raises(MiniLean::Error) do
      @k.kernel_check(app(const("Nat.succ"), @nat))
    end

    assert_equal "expected [\"const\", \"Nat\", []], inferred [\"sort\", 1]", error.message
    assert_equal "(kernel) application type mismatch\n  Nat.succ Nat\nargument has type\n  Type\nbut function has type\n  Nat → Nat",
                 error.official_message
  end

  def test_function_and_projection_messages_use_official_surface_syntax
    function_error = assert_raises(MiniLean::Error) { @k.kernel_check(app(nat(0), nat(0))) }
    projection_error = assert_raises(MiniLean::Error) { @k.kernel_check(proj("Nat", 0, nat(0))) }

    assert_equal "(kernel) function expected\n  @0 0", function_error.official_message
    assert_equal "(kernel) invalid projection\n  0.1", projection_error.official_message
  end

  def test_declaration_mismatch_retains_given_and_expected_types
    error = assert_raises(MiniLean::Error) do
      @k.add_decl_core(:definition, name: "ProbeMessage", type: @nat, value: @nat, hint: :opaque)
    end

    assert_equal "(kernel) declaration type mismatch, 'ProbeMessage' has type\n  Type\nbut it is expected to have type\n  Nat",
                 error.official_message
  end

  def test_other_exception_adds_the_kernel_prefix
    error = assert_raises(MiniLean::Error) { @k.kernel_check(var(0)) }

    assert_equal MiniLean::Diagnostics::LOOSE_VARIABLE, error.message
    assert_equal "(kernel) type checker does not support loose bound variables, replace them with free variables before invoking it",
                 error.official_message
  end

  def test_theorem_mismatch_retains_declaration_context
    statement = pi(sort(:u), pi(var(0), app(const("Eq", :u), var(1), var(0), var(0)), name: "x"), name: "α")
    error = assert_raises(MiniLean::Error) do
      @k.theorem("Probe", statement, nat(0), levels: [:u])
    end

    assert_equal :theorem, error.declaration.fetch(:kind)
    assert_equal "(kernel) declaration type mismatch, 'Probe' has type\n  Nat\nbut it is expected to have type\n  ∀ (α : Sort u) (x : α), x = x",
                 error.official_message
  end

  def test_anonymous_binder_ids_do_not_leak_into_messages
    error = assert_raises(MiniLean::Error) do
      @k.kernel_check(lam(@nat, proj("Nat", 0, var(0))))
    end

    refute_match(/#<Object:/, error.official_message)
  end
end
