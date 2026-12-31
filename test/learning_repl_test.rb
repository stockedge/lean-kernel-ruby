# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require_relative "../lib/learning_repl"

class LearningReplTest < Minitest::Test
  def setup
    @output = StringIO.new
    @repl = MiniLean::LearningRepl.new(output: @output)
  end

  def test_parser_handles_dependent_identity_and_forall_arrow
    term, type = MiniLean::Elaborator.new(@repl.checker).elaborate(
      MiniLean::LeanSyntaxParser.new.parse("fun (A : Type) => fun (x : A) => x")
    )
    assert_equal "lam", term.first
    assert_equal "pi", type.first
    assert @repl.checker.check(term, type)

    surface = MiniLean::LeanSyntaxParser.new.parse("forall (A : Type), A -> A")
    type_term, = MiniLean::Elaborator.new(@repl.checker).elaborate(surface)
    assert_equal "pi", type_term.first
    assert @repl.checker.check(type_term, @repl.checker.infer(type_term))
  end

  def test_parser_supports_multiple_binders_and_unicode_arrows
    parser = MiniLean::LeanSyntaxParser.new
    lambda_ast = [:lam, "A", [:sort, 1], [:lam, "x", [:name, "A"], [:name, "x"]]]
    forall_ast = [:pi, "A", [:sort, 1], [:pi, "x", [:name, "A"], [:name, "A"]]]

    assert_equal lambda_ast, parser.parse("fun (A : Type) (x : A) => x")
    assert_equal lambda_ast, parser.parse("fun (A : Type) (x : A) ⇒ x")
    assert_equal lambda_ast, parser.parse("fun (A : Type) (x : A) ↦ x")
    assert_equal forall_ast, parser.parse("forall (A : Type) (x : A), A")
    assert_equal forall_ast, parser.parse("∀ (A : Type) (x : A), A")
    assert_equal parser.parse("A -> A"), parser.parse("A → A")
  end

  def test_parser_returns_let_ast_with_optional_annotation_and_nested_scope
    parser = MiniLean::LeanSyntaxParser.new
    expected = [:let, "x", nil, [:nat, 4],
                [:let, "y", [:name, "Nat"], [:name, "x"], [:name, "y"]]]

    assert_equal expected, parser.parse("let x := 4; let y : Nat := x; y")
  end

  def test_shadowed_binder_resolves_to_nearest_name
    surface = MiniLean::LeanSyntaxParser.new.parse("fun (x : Nat) => fun (x : Nat) => x")
    term, = MiniLean::Elaborator.new(@repl.checker).elaborate(surface)
    assert_equal ["lam", ["const", "Nat", []], ["lam", ["const", "Nat", []], ["var", 0], "x", "default"], "x", "default"], term
  end

  def test_literals_check_and_reduce
    assert_equal [:check, ["nat", 12], ["const", "Nat", []]], @repl.process_line("#check 12")
    assert_equal [:reduce, ["nat", 12]], @repl.process_line("#reduce 12")
    assert_equal [:reduce, ["nat", 9]], @repl.process_line("#reduce (fun (x : Nat) => x) 9")
    assert_equal [:whnf, ["nat", 9]], @repl.process_line("#whnf (fun (x : Nat) => x) 9")
  end

  def test_repl_elaborates_multiple_binders_and_nested_lets
    lambda_result = @repl.process_line("#check fun (A : Type) (x : A) => x")
    forall_result = @repl.process_line("#check ∀ (A : Type) (x : A), A")
    arrow_result = @repl.process_line("#check Nat → Nat")
    let_result = @repl.process_line("#check let x := 4; let y : Nat := x; y")
    local_type_let_result = @repl.process_line("#check let A := Nat; let x : A := 3; x")

    assert_equal :check, lambda_result.first
    assert_equal "lam", lambda_result[1][0]
    assert_equal "pi", lambda_result[2][0]
    assert_equal :check, forall_result.first
    assert_equal "pi", forall_result[1][0]
    assert_equal :check, arrow_result.first
    assert_equal "pi", arrow_result[1][0]
    assert_equal :check, let_result.first
    assert_equal "Nat", let_result[2][1]
    assert_equal :check, local_type_let_result.first
    assert_equal "Nat", local_type_let_result[2][1]
  end

  def test_macro_can_return_let_surface_ast
    @repl.register_macro("letFour", arity: 0) do
      [:let, "x", nil, [:nat, 4], [:name, "x"]]
    end

    result = @repl.process_line("#check @letFour()")

    assert_equal :check, result.first
    assert_equal ["const", "Nat", []], result.last
  end

  def test_multiple_binder_syntax_passes_real_official_lean_verification
    result = @repl.process_line("#verify fun (A : Type) (x : A) ⇒ x")

    assert_equal :verify, result.first
    assert_equal :accepted, result[1]
  end

  def test_trace_command_returns_structured_inference_and_reduction
    result = @repl.process_line("#trace (fun (x : Nat) => x) 9")

    assert_equal :trace, result.first
    details = result.fetch(1)
    assert_equal ["nat", 9], details.fetch(:whnf)
    assert_equal ["const", "Nat", []], details.fetch(:type)
    assert_equal "app", details.fetch(:term).first
    assert details.fetch(:events).any? { |event| event[:event] == :step }
    assert_match(/項:/, @output.string)
    assert_match(/型:/, @output.string)
    assert_match(/推論・簡約の実行木/, @output.string)
  end

  def test_trace_command_expands_macros_and_recovers_after_errors
    @repl.register_macro("identity9", arity: 0) do
      [:app, [:lam, "x", [:name, "Nat"], [:name, "x"]], [:nat, 9]]
    end

    failed = @repl.process_line("#trace unknownName")
    successful = @repl.process_line("#trace @identity9()")

    assert_equal :error, failed.first
    assert_equal :trace, successful.first
    assert_equal ["nat", 9], successful.last.fetch(:whnf)
    assert_match(/error:/, @output.string)
    assert_match(/カーネルの頭部簡約/, @output.string)
  end

  def test_top_level_macro_is_constrained_and_expanded
    @repl.register_macro("identity", arity: 1) { |type| [:lam, "x", type, [:name, "x"]] }
    result = @repl.process_line("#check @identity(Nat)")
    assert_equal :check, result.first
    assert_equal "pi", result.last.first
    assert_match(/: \["pi"/, @output.string)
  end

  def test_malformed_input_reports_error_and_next_line_recovers
    first = @repl.process_line("#check fun (x : Nat) x")
    second = @repl.process_line("#check 3")
    assert_equal :error, first.first
    assert_equal :check, second.first
    assert_match(/error:/, @output.string)
    assert_match(/\["nat", 3\]/, @output.string)
  end

  def test_macro_must_be_registered_with_matching_arity
    result = @repl.process_line("#check @nope(Nat)")
    assert_equal :error, result.first
    assert_match(/unknown macro/, result.last)
  end

  def test_macro_call_cannot_be_nested_under_a_binder
    @repl.register_macro("identity", arity: 1) { |type| [:lam, "x", type, [:name, "x"]] }
    result = @repl.process_line("#check fun (A : Type) => @identity(A)")
    assert_equal :error, result.first
    assert_match(/expected an expression/, result.last)
  end
end
