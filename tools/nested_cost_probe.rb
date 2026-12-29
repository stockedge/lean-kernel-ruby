# frozen_string_literal: true

require_relative "limit_probe"

module NestedCostProbe
  extend MiniLean::Terms
  module_function

  def rows
    k = MiniLean::Prelude.new
    tree = const("CostTree")
    list = app(const("List", 0), tree)
    fields = { plain: tree, list: list, deep: app(const("List", 0), list), fn: pi(const("Nat"), list) }
    costs = fields.map do |label, field|
      families = { "CostTree" => [sort(1), { "CostTree.mk" => pi(field, tree) }] }
      result = LimitProbe.measure_cost(k, label, :inductive, { families: families })
      raise result unless result.end_with?(" ok")
      "NESTCOST #{label} #{result.split.fetch(2)}"
    end
    type = sort(1)
    children = app(const("List", 0), app(tree, var(0)))
    ctor = pi(type, pi(children, app(tree, var(1))))
    costs << parameter_cost(k, :parameter, 1, pi(type, type), ctor)
    children = app(const("List", 0), app(tree, var(1), var(0)))
    ctor = pi(type, pi(type, pi(children, app(tree, var(2), var(1)))))
    costs << parameter_cost(k, :pair, 2, pi(type, pi(type, type)), ctor)
    box = const("CostBox")
    pack = pi(type, pi(var(0), app(box, var(1), const("Nat.zero"))), info: :implicit)
    k.inductive({ "CostBox" => [pi(type, pi(const("Nat"), type)), { "CostBox.pack" => pack }] },
                parameters: 1)
    indexed = app(box, tree, var(0))
    costs << parameter_cost(k, :indexed, 0, type, pi(const("Nat"), pi(indexed, tree)))
  end

  def parameter_cost(k, label, count, signature, ctor)
    families = { "CostTree" => [signature, { "CostTree.mk" => ctor }] }
    result = LimitProbe.measure_cost(k, label, :inductive, { families: families, parameters: count })
    raise result unless result.end_with?(" ok")
    "NESTCOST #{label} #{result.split.fetch(2)}"
  end

  def compare
    expected = LimitProbe.run("tools/NestedCost.lean").lines.grep(/^NESTCOST /).map(&:strip)
    actual = rows
    abort "nested Lean #{expected} Ruby #{actual}" unless actual == expected
    puts actual
  end
end

NestedCostProbe.compare if $PROGRAM_NAME == __FILE__
