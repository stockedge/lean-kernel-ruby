# frozen_string_literal: true

require "open3"
require_relative "../lib/expr_public"
require_relative "../lib/terms"

module ExprPublicNativeProbe
  module_function

  def expected_rows
    nat = ["const", "Nat", []]
    b0 = ["var", 0]
    b1 = ["var", 1]
    arrows = {
      "arrow-plain" => ["pi", nat, nat],
      "arrow-dependent" => ["pi", nat, b0],
      "arrow-outer-bvar" => ["pi", nat, b1],
      "arrow-non-pi" => ["lam", nat, b0]
    }
    rows = arrows.map { |label, term| "EXPRNATIVE #{label} #{MiniLean::ExprPublic.arrow?(term)}" }
    values = {
      "out" => [["app", ["const", "outParam", []], nat], nat],
      "semi" => [["app", ["const", "semiOutParam", []], nat], nat],
      "opt" => [["app", ["app", ["const", "optParam", []], nat], ["nat", 3]], nat],
      "auto" => [["app", ["app", ["const", "autoParam", []], nat], ["nat", 3]], nat],
      "nested" => [["app", ["const", "outParam", []], ["app", ["app", ["const", "optParam", []], nat], ["nat", 3]]], nat],
      "inner" => [["app", ["const", "List", []], ["app", ["const", "outParam", []], nat]],
                  ["app", ["const", "List", []], ["app", ["const", "outParam", []], nat]]],
      "unrecognized" => [["const", "unknownAnnotation", []], ["const", "unknownAnnotation", []]]
    }
    rows + values.map do |label, (input, expected)|
      result = MiniLean::ExprPublic.consume_type_annotations(input)
      "EXPRNATIVE consume-#{label} #{MiniLean::Terms.expr_equal?(result, expected)}"
    end + cache_rows
  end

  def cache_rows
    em = ["mvar", "m"]
    fm = ["fvar", "f"]
    lm = [:mvar, :u]
    lp = :v
    const_level = ["const", "C", [[:max, lp, [:succ, lm]]]]
    level_sort = ["sort", [:imax, lm, [:succ, lp]]]
    cases = {
      "bvar" => ["var", 2],
      "fvar" => fm,
      "expr-mvar" => em,
      "sort-zero" => ["sort", 0],
      "sort-univ-mvar" => level_sort,
      "const" => ["const", "Nat", []],
      "const-univ-param" => ["const", "Poly", [lp]],
      "app-mixed" => ["app", ["app", ["const", "f", []], fm], ["app", em, ["var", 3]]],
      "lambda" => ["lam", ["const", "Nat", []], ["var", 0]],
      "forall-mixed" => ["pi", const_level, ["app", ["var", 0], ["fvar", "g"]]],
      "let-mixed" => ["let", ["sort", lm], fm, ["app", em, ["var", 4]], "x", false],
      "nat-literal" => ["nat", 4],
      "string-literal" => ["str", "s"],
      "mdata-mixed" => ["mdata", {}, ["app", fm, ["sort", lp]]],
      "projection-mixed" => ["proj", "Pair", 0, ["app", em, ["var", 5]]]
    }
    cases.map do |label, term|
      signature = MiniLean::ExprPublic.cache_signature(term)
      "EXPRCACHE #{label} cpp=#{signature} lean=#{signature}"
    end
  end

  def compare!
    exe = ENV.fetch("LEAN_EXPR_PUBLIC_NATIVE", File.expand_path("../tmp/expr_public_native.exe", __dir__))
    raise "build with tools/build_expr_public_native.ps1 first" unless File.file?(exe)
    output, status = Open3.capture2e(exe)
    raise "native expression harness failed: #{output}" unless status.success?
    native = output.lines.grep(/^EXPRNATIVE |^EXPRCACHE /).map(&:strip)
    expected = expected_rows
    raise "native/Ruby expression mismatch: native #{native.inspect}; Ruby #{expected.inspect}" unless native == expected
    puts "LEAN C++ expr.cpp と Ruby が一致: #{native.length}判定"
    true
  end
end

ExprPublicNativeProbe.compare! if $PROGRAM_NAME == __FILE__
