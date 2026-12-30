# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/diagnostic_names_probe"

class DiagnosticNamesTest < Minitest::Test
  def test_all_exception_variants_match_fixed_official_messages
    expected = {
      "unknown" => "(kernel) unknown constant '«name with space»'",
      "already" => "(kernel) constant has already been declared '«a.b»'",
      "decl" => "(kernel) declaration type mismatch, '«name with space»' has type\n  Type\nbut it is expected to have type\n  Nat",
      "mvars" => "(kernel) declaration has metavariables '«parent name».2'",
      "fvars" => "(kernel) declaration has free variables '«name with space»', expression: \n  «local»",
      "fvar_plain" => "(kernel) declaration has free variables '«name with space»', expression: \n  f",
      "fvar_keyword" => "(kernel) declaration has free variables '«name with space»', expression: \n  «fun»",
      "fun" => "(kernel) function expected\n  «parent name».2 Nat",
      "type" => "(kernel) type expected\n  0",
      "let" => "(kernel) let-declaration type mismatch '«a.b»'",
      "expr" => "(kernel) type mismatch at\n  0",
      "app" => "(kernel) application type mismatch\n  «parent name».2 Nat\nargument has type\n  Type\nbut function has type\n  Nat → Nat",
      "proj" => "(kernel) invalid projection\n  Nat.1",
      "theorem" => "(kernel) type of theorem '«a.b»' is not a proposition\n  Nat",
      "other" => "(kernel) custom diagnostic text",
      "timeout" => "(kernel) deterministic timeout",
      "memory" => "(kernel) excessive memory consumption detected",
      "depth" => "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit",
      "interrupted" => "(kernel) interrupted",
      "identifier_space" => "(kernel) unknown constant '«name with space»'",
      "identifier_dot" => "(kernel) unknown constant '«a.b»'",
      "identifier_reserved" => "(kernel) unknown constant 'fun'",
      "identifier_subscript" => "(kernel) unknown constant 'x₂'",
      "identifier_subscriptLetter" => "(kernel) unknown constant 'xₐ'",
      "identifier_letterlike" => "(kernel) unknown constant '℘'",
      "identifier_latinExtended" => "(kernel) unknown constant 'é'",
      "identifier_excludedGreek" => "(kernel) unknown constant '«λ»'",
      "identifier_excludedPi" => "(kernel) unknown constant '«Π»'",
      "identifier_combining" => "(kernel) unknown constant '«é»'",
      "identifier_symbol" => "(kernel) unknown constant '«☃»'",
      "identifier_multiplication" => "(kernel) unknown constant '«×»'",
      "identifier_leadingDigit" => "(kernel) unknown constant '«2x»'",
      "identifier_bangQuestion" => "(kernel) unknown constant 'x!?'",
      "identifier_underscore" => "(kernel) unknown constant 'x_y'",
      "identifier_hole" => "(kernel) unknown constant '_'",
      "identifier_hashPseudo" => "(kernel) unknown constant '#0'",
      "identifier_questionPseudo" => "(kernel) unknown constant '?u'",
      "identifier_openingQuote" => "(kernel) unknown constant '««»'",
      "identifier_closer" => "(kernel) unknown constant 'has»closer'"
    }

    assert_equal expected, DiagnosticNamesProbe.ruby_messages
  end

  def test_exact_lean_identifier_character_ranges
    formatter = MiniLean::KernelDiagnosticFormatter
    {
      "x₂" => "x₂", "xₐ" => "xₐ", "℘" => "℘", "é" => "é", "fun" => "fun",
      "λ" => "«λ»", "Π" => "«Π»", "é" => "«é»", "☃" => "«☃»", "×" => "«×»",
      "_" => "_", "#0" => "#0", "?u" => "?u", "«" => "««»"
    }.each do |source, expected|
      assert_equal expected, formatter.name(source), source
    end
  end
end
