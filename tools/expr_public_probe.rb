# frozen_string_literal: true

require "open3"
require_relative "../lib/expr_public"

module ExprPublicProbe
  module_function

  def row(label, term)
    "EXPRPUBLIC #{label} atomic=#{MiniLean::ExprPublic.atomic?(term)} range=#{MiniLean::ExprPublic.loose_bvar_range(term)} has0=#{MiniLean::ExprPublic.has_loose_bvar?(term, 0)} has1=#{MiniLean::ExprPublic.has_loose_bvar?(term, 1)} have=#{MiniLean::ExprPublic.have?(term)}"
  end

  def ruby_rows
    nat = ["const", "Nat", []]
    b0 = ["var", 0]
    b1 = ["var", 1]
    [
      row("bvar0", b0), row("bvar1", b1), row("constant", nat),
      row("app", ["app", ["const", "f", []], b1]),
      row("mdata", ["mdata", {}, b1]), row("projection", ["proj", "Pair", 0, b1]),
      row("pi-arrow", ["pi", nat, nat]),
      row("pi-dependent", ["pi", nat, b0]), row("pi-loose-outer", ["pi", nat, b1]),
      row("have", ["let", nat, ["nat", 1], nat, "x", true]),
      row("let", ["let", nat, ["nat", 1], b0, "x", false])
    ] + ["EXPRPUBLIC consume=#{MiniLean::ExprPublic.consume_type_annotations(["app", ["const", "outParam", []], ["app", ["app", ["const", "optParam", []], nat], ["var", 4]]]) == nat} nested=#{MiniLean::ExprPublic.consume_type_annotations(["app", ["const", "List", []], ["app", ["const", "outParam", []], nat]]) == ["app", ["const", "List", []], ["app", ["const", "outParam", []], nat]]}"]
  end

  def compare!
    output, status = Open3.capture2e("lean", "--run", File.join(__dir__, "ExprPublic.lean"))
    raise "official Lean expression helper probe failed: #{output}" unless status.success?
    official = output.lines.grep(/^EXPRPUBLIC /).map(&:strip)
    actual = ruby_rows
    raise "expression helper mismatch: Lean #{official.inspect}; Ruby #{actual.inspect}" unless official == actual
    puts "公式 Lean expression helpers と Ruby が一致: #{actual.length}判定"
    true
  end
end

ExprPublicProbe.compare! if $PROGRAM_NAME == __FILE__
