# frozen_string_literal: true

require "json"
require "open3"
require_relative "../lib/prelude"

module DiagnosticNamesProbe
  module_function

  def ruby_messages
    checker = MiniLean::Prelude.new
    unusual = "«name with space»"
    dotted = "«a.b»"
    nested = "«parent name».2"
    nat = ["const", "Nat", []]
    raw_zero = ["nat", 0]
    rows = {
      "unknown" => [:unknownConstant, { name: unusual }],
      "already" => [:alreadyDeclared, { name: dotted }],
      "decl" => [:declTypeMismatch, { actual: ["sort", 1] }],
      "mvars" => [:declHasMVars, { name: nested, term: ["mvar", "hole"] }],
      "fvars" => [:declHasFVars, { name: unusual, term: ["fvar", "local"] }],
      "fvar_plain" => [:declHasFVars, { name: unusual, term: ["fvar", "f"] }],
      "fvar_keyword" => [:declHasFVars, { name: unusual, term: ["fvar", "fun"] }],
      "fun" => [:funExpected, { application: ["app", ["const", nested, []], nat] }],
      "type" => [:typeExpected, { term: raw_zero }],
      "let" => [:letTypeMismatch, { name: dotted, actual: ["sort", 1], expected: nat }],
      "expr" => [:exprTypeMismatch, { term: raw_zero, expected: ["sort", 1] }],
      "app" => [:appTypeMismatch, {
        application: ["app", ["const", nested, []], nat],
        fun_type: ["pi", nat, nat], actual: ["sort", 1]
      }],
      "proj" => [:invalidProj, { projection: ["proj", "Nat", 0, nat] }],
      "theorem" => [:thmTypeIsNotProp, { name: dotted, term: nat }],
      "other" => [:other, { message: "custom diagnostic text"}],
      "timeout" => [:deterministicTimeout, {}],
      "memory" => [:excessiveMemory, {}],
      "depth" => [:deepRecursion, {}],
      "interrupted" => [:interrupted, {}]
    }

    messages = rows.to_h do |label, (kind, details)|
      error = MiniLean::Error.new(details.delete(:message), kind: kind, **details)
      error.capture_environment(checker)
      error.capture_context([], {}) if contextual?(kind)
      if kind == :declTypeMismatch
        error.capture_declaration(:definition, name: unusual, type: nat,
                                  value: raw_zero, hint: :opaque)
      end
      [label, error.official_message]
    end

    identifier_names.each do |label, name|
      error = MiniLean::Error.new("unknown", kind: :unknownConstant, name: name)
      error.capture_environment(checker)
      messages["identifier_#{label}"] = error.official_message
    end
    messages
  end

  def contextual?(kind)
    %i[funExpected typeExpected letTypeMismatch exprTypeMismatch appTypeMismatch invalidProj].include?(kind)
  end

  def identifier_names
    {
      "space" => "«name with space»", "dot" => "«a.b»", "reserved" => "fun",
      "subscript" => "x₂", "subscriptLetter" => "xₐ", "letterlike" => "℘",
      "latinExtended" => "é", "excludedGreek" => "«λ»", "excludedPi" => "«Π»",
      "combining" => "«é»", "symbol" => "«☃»", "multiplication" => "«×»",
      "leadingDigit" => "«2x»", "bangQuestion" => "x!?", "underscore" => "x_y",
      "hole" => "_", "hashPseudo" => "#0", "questionPseudo" => "?u",
      "openingQuote" => "««»",
      "closer" => "has»closer"
    }
  end

  def official_data
    output, status = Open3.capture2("lean", File.join(__dir__, "DiagnosticNames.lean"))
    abort output unless status.success?
    tokens = JSON.parse(output.lines.find { |line| line.start_with?("TOKEN ") }.delete_prefix("TOKEN "))
    messages = output.lines.grep(/^NAME /).to_h do |line|
      _, label, json = line.chomp.split(" ", 3)
      [label, JSON.parse(json)]
    end
    [tokens, messages]
  end

  def compare
    official_tokens, official = official_data
    token_difference = [official_tokens.sort - MiniLean::KernelDiagnosticFormatter::FVAR_TOKENS.sort,
                        MiniLean::KernelDiagnosticFormatter::FVAR_TOKENS.sort - official_tokens.sort]
    abort "Lean parser token snapshot differs: #{token_difference}" unless token_difference == [[], []]
    ruby = ruby_messages
    return puts("OFFICIAL DIAGNOSTIC NAMES #{official.size} cases") if official == ruby

    warn "Lean only: #{official.to_a - ruby.to_a}"
    warn "Ruby only: #{ruby.to_a - official.to_a}"
    abort "official diagnostic message mismatch"
  end
end

DiagnosticNamesProbe.compare if $PROGRAM_NAME == __FILE__
