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
