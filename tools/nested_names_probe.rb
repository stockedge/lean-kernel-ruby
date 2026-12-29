# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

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

  def snapshot(env)
    u = sort(1)
    tree = const("SnapTree")
    child = app(const("List", 0), app(tree, var(0)))
    body = pi(child, app(tree, var(1)))
    cases = { "SnapTree.node" => pi(u, body, name: "first", info: :implicit),
              "SnapTree.later" => pi(u, body, name: "later"),
              "SnapTree.bad" => pi(u, const("MissingSnap")) }
    env.inductive({ "SnapTree" => [pi(u, u, name: "x"), cases] }, parameters: 1)
    raise "expected unknown constant"
  rescue MiniLean::Error => error
    raise unless error.kind == :unknownConstant && error.details[:name] == "MissingSnap"
    error.environment
  end

  def snapshot_rows
    env = snapshot(MiniLean::Prelude.new)
    %w[SnapTree _nested.List_1].map do |name|
      info = env.constant_info(name)
      details = info.details
      group = details.fetch(:all).join(", ")
      constructors = details.fetch(:constructors).join(", ")
      ["NESTNAME snapshot", name, info.type[3], info.type[4] == "implicit",
       details.fetch(:nested), details.fetch(:recursive), "[#{group}]", "[#{constructors}]"].join(" ")
    end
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
    actual = rows + snapshot_rows
    abort "Lean #{expected} Ruby #{actual}" unless expected == actual
    puts actual
  end
end

NestedNamesProbe.compare if $PROGRAM_NAME == __FILE__
