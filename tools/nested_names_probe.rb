# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module NestedNamesProbe
  extend MiniLean::Terms
  module_function

  def register(name, ctor, mode = :normal)
    env = MiniLean::Checker.new
    u = sort(1)
    env.declare("Nat", u)
    mk = pi(u, pi(var(0), app(const(name), var(1))))
    env.inductive({ name => [pi(u, u), { ctor => mk }] }, parameters: 1)
    tree = const("NameTree")
    arg = mode == :negative ? pi(tree, const("Nat")) : tree
    node = pi(app(const(name), arg), tree)
    env.add_decl_core(:inductive, families: { "NameTree" => [u, { "NameTree.mk" => node }] })
  end

  def rows
    cases = { simple: "BagTest.mk", external: "makeBag", dotted: "«Bag.Test».mk", root: "UniqueMK", similar: "BagTestX.mk",
              deep: "BagTest.More.mk", quoted: "«BagTest.mk»", number: "BagTest.3.mk" }
    parents = { number: "BagTest.3", dotted: "«Bag.Test»", root: "[anonymous]" }
    cases.to_a.product(%i[normal negative]).map do |(label, ctor), mode|
      name = parents.fetch(label, "BagTest")
      prefix = "NESTNAME #{label} #{mode}"
      begin
        env = register(name, ctor, mode)
        rule = env.constant_info("NameTree.rec_1").details.fetch(:rules).first
        raise "wrong restored constructor" unless rule.fetch(:constructor) == ctor
        "#{prefix} ok"
      rescue MiniLean::Error => error
        detail = error.kind == :alreadyDeclared ? "duplicate #{error.details.fetch(:name)}" : error.message
        "#{prefix} #{detail}"
      end
    end
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "NestedNames.lean"))
    abort output unless status.success?
    expected = output.lines.grep(/^NESTNAME /).map(&:strip)
    actual = rows
    abort "Lean #{expected} Ruby #{actual}" unless expected == actual
    puts actual
  end
end

NestedNamesProbe.compare if $PROGRAM_NAME == __FILE__
