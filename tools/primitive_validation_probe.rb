# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module PrimitiveValidationProbe
  extend MiniLean::Terms
  module_function

  def families(label)
    case label
    when "nat-empty-prop" then { "Nat" => [sort(0), {}] }
    when "nat-two-ctors"
      n = const("Nat")
      { "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n, name: "n") }] }
    when "bool-one-ctor" then { "Bool" => [sort(1), { "Bool.only" => const("Bool") }] }
    when "string-empty-prop" then { "String" => [sort(0), {}] }
    when "nat-ctor-control" then { "Nat" => [sort(0), {}] }
    when "nat-ctor-collision"
      n = const("Nat")
      { "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n, name: "n") }] }
    else raise "unknown primitive validation case: #{label}"
    end
  end

  def accepted?(label)
    checker = MiniLean::Checker.new
    if label == "nat-rec-collision"
      checker = checker.add_decl_core(:axiom, name: "Nat.rec", type: sort(0))
    elsif label == "nat-ctor-control" || label == "nat-ctor-collision"
      checker = checker.add_decl_core(:axiom, name: "Nat.zero", type: sort(0))
    end

    family_label = label == "nat-rec-collision" ? "nat-empty-prop" : label
    checker.add_decl_core(:inductive, families: families(family_label))
    true
  rescue MiniLean::Error
    false
  end

  def compare
    output, status = Open3.capture2e("lean", "--run", "tools/PrimitiveValidation.lean")
    abort output unless status.success?
    rows = output.lines.grep(/^PRIMDECL /).map(&:strip)
    labels = %w[nat-empty-prop nat-two-ctors bool-one-ctor string-empty-prop nat-rec-collision nat-ctor-control nat-ctor-collision]
    abort "missing primitive declaration probes: #{rows}" unless rows.map { |line| line.split[1] } == labels
    rows.each do |line|
      _, label, expected = line.split
      actual = accepted?(label).to_s
      abort "Lean #{line}, Ruby PRIMDECL #{label} #{actual}" unless expected == actual
      puts line
    end
  end
end

PrimitiveValidationProbe.compare if $PROGRAM_NAME == __FILE__
