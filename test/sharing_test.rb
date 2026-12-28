# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/module_replay"

class SharingTest < Minitest::Test
  include MiniLean::Terms

  def test_backward_references_only
    nodes = [var(0), ["app", ["ref", 0], ["ref", 0]]]
    term = Signature.new("shared", ["ref", 1], [], nodes: nodes).type
    assert_same term[1], term[2]
    [-1, 0, 1].each do |index|
      assert_raises(RuntimeError) { Signature.new("bad", sort(0), [], nodes: [["ref", index]]) }
    end
  end

  def test_depth_matters_for_shared_variables
    x = var(0)
    term = app(x, lam(sort(0), x))
    assert_equal app(nat(3), lam(sort(0), x)), substitute(term, nat(3))
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) { checker.declare("open", term) }
    assert_match(/loose/, error.message)
  end

  def test_shared_tree_does_not_need_expansion
    tree = var(0)
    40.times { tree = app(tree, tree) }
    changed = substitute(tree, nat(2))
    assert_same changed[1], changed[2]
    index = MiniLean::TermIndex.new
    assert_equal index.id(changed), index.id(changed.dup)
    refute_equal index.id(tree), index.id(changed)
    deep = var(0)
    8000.times { deep = app(const("f"), deep) }
    assert_equal index.id(deep), index.id(deep.dup)
  end

  def test_distinct_proofs_are_checked_before_registration
    rows = [["A", "P", sort(0)], ["A", "p", const("P")], ["B", "q", const("P")]].map do |source, name, type|
      deps = name == "P" ? [] : ["P"]
      [source, { "kind" => "axiom", "name" => name, "type" => type, "deps" => deps, "levels" => [] }]
    end
    %w[p q].each do |proof|
      rows << [proof, { "kind" => "theorem", "name" => "t", "type" => const("P"),
                        "levels" => [], "body" => const(proof), "deps" => ["P", proof] }]
    end
    run = -> { ModuleReplay.new(ModuleReplay.merge_modules(rows)).run(roots: ["t"]) }
    assert_equal ["checked"], run.call.fetch("t")
    rows.last.last["body"] = sort(0)
    assert_equal "failed", run.call.fetch("t").first
    rows.last.last["type"] = sort(1)
    assert_equal ["failed", "conflicting theorem type"], run.call.fetch("t")
  end
end
