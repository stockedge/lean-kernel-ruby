# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/module_replay"

class ModuleReplayTest < Minitest::Test
  include MiniLean::Terms

  def row(name, kind, type, body = nil, deps = [])
    { "name" => name, "kind" => kind, "levels" => [], "type" => type,
      "body" => body, "deps" => deps, "hint" => 0 }
  end

  def test_dependency_order_and_invalid_body
    base = row("Z", "axiom", sort(1))
    good = row("A", "definition", sort(1), const("Z"), ["Z"])
    bad = row("B", "definition", sort(1), sort(1))
    child = row("C", "definition", sort(1), const("B"), ["B"])
    results = ModuleReplay.new([good, child, bad, base]).run
    assert_equal ["assumed"], results["Z"]
    assert_equal ["checked"], results["A"]
    assert_equal "failed", results["B"].first
    assert_equal ["blocked", "B", "failed"], results["C"]
  end

  def test_missing_proof_and_cycle
    theorem = row("gap", "theorem", sort(0))
    cycle = row("loop", "definition", sort(1), const("loop"), ["loop"])
    results = ModuleReplay.new([theorem, cycle]).run
    assert_equal ["failed", "missing body"], results["gap"]
    assert_equal ["blocked", "loop", "cycle"], results["loop"]
    assert_raises(RuntimeError) { ModuleReplay.new([cycle, cycle]) }
  end

  def test_unsafe_axiom_cannot_leak
    unsafe = row("U", "axiom", sort(1)).merge("unsafe" => true)
    safe = row("S", "definition", sort(1), const("U"), ["U"])
    results = ModuleReplay.new([safe, unsafe]).run
    assert_equal ["assumed", :unsafe], results["U"]
    assert_match(/cannot use unsafe/, results["S"].last)
  end

  def test_merge_only_identical_entries_from_distinct_modules
    entry = row("A", "axiom", sort(1))
    rows = [["First", entry], ["Second", entry.dup]]
    assert_equal [entry], ModuleReplay.merge_modules(rows)
    assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows + [rows.first]) }
    rows.last.last["type"] = sort(0)
    assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows) }
  end
end
