# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module InductiveValidationProbe
  extend MiniLean::Terms
  module_function

  def verdict(label)
    yield
    "INDVAL #{label} ok"
  rescue MiniLean::Error => error
    if error.kind == :alreadyDeclared
      "INDVAL #{label} duplicate:#{error.details.fetch(:name)}"
    else
      "INDVAL #{label} rejected"
    end
  end

  def error_text
    yield
    "accepted"
  rescue MiniLean::Error => error
    error.message
  end

  def checker(needs_prelude: false, nat: false)
    env = needs_prelude ? MiniLean::Prelude.new : MiniLean::Checker.new
    env.declare("Nat", sort(1)) if nat
    env
  end

  def rows
    u = sort(1)
    nat = const("Nat")
    tree = const("PosTree")
    bad_pos = { "PosTree" => [u, { "PosTree.mk" => pi(pi(tree, nat), tree) }] }

    nested = app(const("List", 1), const("ListTree"))
    good_pos = { "ListTree" => [sort(2), { "ListTree.mk" => pi(nested, const("ListTree")) }] }

    param = const("Uniform")
    nonuniform = pi(u, pi(app(param, nat), app(param, var(1)), name: "x", info: :default),
                    name: "A", info: :implicit)
    bad_param = { "Uniform" => [pi(u, u), { "Uniform.mk" => nonuniform }] }

    mutual_dup = {
      "MutLeft" => [u, { "MutShared.mk" => const("MutLeft") }],
      "MutRight" => [u, { "MutShared.mk" => const("MutRight") }]
    }
    mutual_return = {
      "MutRetLeft" => [u, { "MutRetLeft.mk" => const("MutRetRight") }],
      "MutRetRight" => [u, { "MutRetRight.mk" => const("MutRetRight") }]
    }
    rec_collision = {
      "RecCollision" => [u, { "RecCollision.rec" => const("RecCollision") }]
    }
    indexed = const("IndexRecursive")
    tag = const("IndexTag")
    recursive_index = pi(const("Nat"), pi(app(indexed, app(tag, app(indexed, var(0)))), app(indexed, var(1))))
    direct_index = pi(const("Nat"), pi(app(indexed, var(0)), app(indexed, var(1))))
    bad_recursive_index = { "IndexRecursive" => [pi(const("Nat"), u), { "IndexRecursive.mk" => recursive_index }] }
    good_direct_index = { "IndexDirect" => [pi(const("Nat"), u), { "IndexDirect.mk" => pi(const("Nat"), pi(app(const("IndexDirect"), var(0)), app(const("IndexDirect"), var(1)))) }] }
    unsafe_bad = {
      "UnsafePos" => [u, { "UnsafePos.mk" => pi(pi(const("UnsafePos"), nat), const("UnsafePos")) }]
    }

    [
      verdict("positivity") { checker(nat: true).inductive(bad_pos) },
      verdict("nested_positive") { checker(needs_prelude: true).inductive(good_pos) },
      verdict("uniform_parameter") { checker(nat: true).inductive(bad_param, parameters: 1) },
      verdict("mutual_ctor_collision") { checker.inductive(mutual_dup) },
      verdict("mutual_return") { checker.inductive(mutual_return) },
      verdict("recursor_collision") { checker.inductive(rec_collision) },
      verdict("recursive_index_occurrence") do
        env = checker(nat: true)
        env.declare("IndexTag", pi(u, const("Nat")))
        env.inductive(bad_recursive_index)
      end,
      error_text do
        env = checker(nat: true)
        env.declare("IndexTag", pi(u, const("Nat")))
        env.inductive(bad_recursive_index)
      end.then { |message| "INDVAL recursive_index_reason #{message}" },
      verdict("recursive_index_direct") { checker(nat: true).inductive(good_direct_index) },
      verdict("unsafe_positivity") { checker(nat: true).inductive(unsafe_bad, unsafe: true) }
    ]
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "InductiveValidation.lean"))
    abort output unless status.success?
    official = output.lines.grep(/^INDVAL /).map(&:strip)
    actual = rows
    abort "Lean #{official.inspect}; Ruby #{actual.inspect}" unless official == actual
    puts actual
  end
end

InductiveValidationProbe.compare if $PROGRAM_NAME == __FILE__
