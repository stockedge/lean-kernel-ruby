# frozen_string_literal: true

require "open3"
require_relative "../lib/expr_hash"
require_relative "../lib/terms"

module ExprHashProbe
  extend MiniLean::Terms
  module_function

  def examples
    nat_type = const("Nat")
    zero = const("Nat.zero")
    u = :u
    nested = lam(nat_type, lam(nat_type, var(1)))
    [
      ["bvar", var(3)],
      ["sortZero", sort(0)],
      ["sortParam", sort(u)],
      ["sortMax", sort([:max, u, 1])],
      ["sortMVar", sort([:mvar, "levelMVar"])],
      ["constSimple", const("a.b")],
      ["constLevels", const("Array", u, [:imax, u, 1])],
      ["constQuotedNumeric", const("«a.b».2")],
      ["constQuotedStringNumber", const("«a.b».«2»")],
      ["fvar", ["fvar", "freeX"]],
      ["mvar", ["mvar", "metaX"]],
      ["app", app(const("Nat.succ"), zero)],
      ["lambda", lam(nat_type, var(0))],
      ["lambdaTagged", ["lam", nat_type, var(0), "renamed", "strictImplicit"]],
      ["pi", pi(nat_type, var(0), name: "x", info: :implicit)],
      ["letDep", bind(nat_type, nat(3), app(const("Nat.succ"), var(0)))],
      ["letNondep", bind(nat_type, nat(3), app(const("Nat.succ"), var(0)), nondep: true)],
      ["natSmall", nat(42)],
      ["natBig", nat((1 << 65) + 123)],
      ["stringEmpty", ["str", ""]],
      ["stringUnicode", ["str", "λ雪🙂"]],
      ["mdataEmpty", ["mdata", [], zero]],
      ["mdataPayload", ["mdata", [["source", { "ofString" => { "v" => "unit-test" } }]], zero]],
      ["projection", ["proj", "Prod", 1, const("Prod.mk", 0, 0)]],
      ["nested", app(nested, zero, nat(9))]
    ]
  end

  def official_rows
    source = File.expand_path("ExprHash.lean", __dir__)
    output, status = Open3.capture2e("lean", "--run", source)
    raise "Lean ExprHash probe failed: #{output}" unless status.success?

    output.lines.filter_map do |line|
      match = line.match(/\A(EXPRHASH|LEVELHASH|NAMEHASH|IDHASH) (\S+) (\d+)\s*\z/)
      [match[1], match[2], match[3].to_i] if match
    end
  end

  def ruby_rows
    examples.map { |label, term| ["EXPRHASH", label, MiniLean::ExprHash.compute(term)] } + [
      ["LEVELHASH", "parameter", MiniLean::ExprHash.compute_level(:u)],
      ["LEVELHASH", "metavariable", MiniLean::ExprHash.compute_level([:mvar, "levelMVar"])],
      ["NAMEHASH", "anonymous", MiniLean::ExprHash.hash_name("[anonymous]")],
      ["NAMEHASH", "hierarchical", MiniLean::ExprHash.hash_name("a.b")],
      ["NAMEHASH", "quotedNumeric", MiniLean::ExprHash.hash_name("«a.b».2")],
      ["NAMEHASH", "quotedStringNumber", MiniLean::ExprHash.hash_name("«a.b».«2»")],
      ["NAMEHASH", "freeX", MiniLean::ExprHash.hash_name("freeX")],
      ["NAMEHASH", "metaX", MiniLean::ExprHash.hash_name("metaX")],
      ["NAMEHASH", "levelMVar", MiniLean::ExprHash.hash_name("levelMVar")],
      ["IDHASH", "fvar", MiniLean::ExprHash.hash_id("freeX")],
      ["IDHASH", "mvar", MiniLean::ExprHash.hash_id("metaX")],
      ["IDHASH", "levelMVar", MiniLean::ExprHash.hash_id("levelMVar")]
    ]
  end

  def run
    official = official_rows
    ruby = ruby_rows
    unless official.sort == ruby.sort
      raise "Lean/Ruby expression hash mismatch\nLean: #{official.sort.inspect}\nRuby: #{ruby.sort.inspect}"
    end
    ruby.each { |kind, label, value| puts "#{kind} #{label} #{value}" }
  end
end

ExprHashProbe.run if $PROGRAM_NAME == __FILE__
