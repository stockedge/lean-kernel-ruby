# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/diagnostic_pretty_probe"

class DiagnosticPrettyTest < Minitest::Test
  include MiniLean::Terms

  def test_official_surface_forms_for_binders_levels_and_compound_expressions
    expected = {
      "piNamedNondep" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (x : Nat), 0 = 0",
      "piNamedFunction" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  Nat → Nat",
      "piTrue" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (x : Nat), True",
      "piCustomPredicate" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (x : Nat), PrettyNatProp x",
      "piAnonymousNondep" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (_ : Nat), 0 = 0",
      "piDependent" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (x : Nat), x = x",
      "piAnonymousDependent" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (_ : Nat), _ = _",
      "piImplicit" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ {x : Nat}, x = x",
      "piStrictImplicit" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ ⦃x : Nat⦄, x = x",
      "piInstanceImplicit" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ [x : Nat], x = x",
      "piShadow" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (x : Nat) {x : Nat}, x = x",
      "piShadowOuterUse" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  (x : Type) → x → x",
      "universeMixed" => "(kernel) declaration type mismatch, 'PrettyProbe' has type\n  Type\nbut it is expected to have type\n  ∀ (α : Sort (max u (v + 1))), α = α",
      "compoundApplicationHead" => "(kernel) function expected\n  Nat.succ 0 1",
      "lambdaApplicationHead" => "(kernel) function expected\n  (@fun x => Nat) 0 1",
      "lambdaAnonymousHead" => "(kernel) function expected\n  (@fun _ => _) 0 1",
      "lambdaImplicitHead" => "(kernel) function expected\n  (@fun {x} => Nat) 0 1",
      "lambdaStrictImplicitHead" => "(kernel) function expected\n  (@fun ⦃x⦄ => Nat) 0 1",
      "lambdaInstanceImplicitHead" => "(kernel) function expected\n  (@fun [Nat] => Nat) 0 1",
      "letApplicationHead" => "(kernel) function expected\n  @(let x := 0;\n      Nat)\n    0",
      "compoundApplicationArgument" => "(kernel) function expected\n  Nat.succ 0 (Nat.succ 0)"
    }

    assert_equal expected, DiagnosticPrettyProbe.ruby_messages
  end

  def test_level_atoms_and_compounds_do_not_assume_array_tags
    parameter = MiniLean::Levels::Parameter.new(name: :u)

    assert_equal "Sort u", MiniLean::KernelDiagnosticFormatter.expression(["sort", parameter])
    assert_equal "Type", MiniLean::KernelDiagnosticFormatter.expression(["sort", 1])
    assert_equal "Sort (max u (v + 1))",
                 MiniLean::KernelDiagnosticFormatter.expression(["sort", [:max, :u, [:succ, :v]]])
  end

  def test_proposition_detection_uses_an_isolated_kernel_budget
    checker = MiniLean::Prelude.new
    nat = const("Nat")
    checker.declare("PrettyNatProp", pi(nat, sort(0)))
    type = pi(nat, app(const("PrettyNatProp"), var(0)), name: "x")
    error = assert_raises(MiniLean::Error) do
      checker.add_decl_core(:definition, name: "PrettyProbe", type: type,
                            value: const("Nat"), hint: :opaque)
    end
    count = MiniLean::Budget.kernel_counter.total

    assert_equal true, error.official_message.include?("∀ (x : Nat), PrettyNatProp x")
    assert_equal count, MiniLean::Budget.kernel_counter.total
  end
end
