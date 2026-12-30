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
    end
  end

  def compare!
    exe = ENV.fetch("LEAN_EXPR_PUBLIC_NATIVE", File.expand_path("../tmp/expr_public_native.exe", __dir__))
    raise "build with tools/build_expr_public_native.ps1 first" unless File.file?(exe)
    output, status = Open3.capture2e(exe)
    raise "native expression harness failed: #{output}" unless status.success?
    native = output.lines.grep(/^EXPRNATIVE /).map(&:strip)
    expected = expected_rows
    raise "native/Ruby expression mismatch: native #{native.inspect}; Ruby #{expected.inspect}" unless native == expected
    puts "LEAN C++ expr.cpp と Ruby が一致: #{native.length}判定"
    true
  end
end

ExprPublicNativeProbe.compare! if $PROGRAM_NAME == __FILE__
