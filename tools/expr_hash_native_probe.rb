# frozen_string_literal: true

require "open3"
require_relative "../lib/expr_hash"
require_relative "../lib/terms"

module ExprHashNativeProbe
  extend MiniLean::Terms
  module_function

  def hash_rows
    quoted = "«a.b»"
    nested = "a.b"
    numeric = "«a.b».2"
    string_number = "«a.b».«2»"
    big_name = ((1 << 100) + 7).to_s
    metadata = ->(value, body = sort(0)) { ["mdata", [["key", value]], body] }
    values = [
      ["name-quoted", const(quoted)], ["name-nested", const(nested)],
      ["name-numeric", const(numeric)], ["name-string-number", const(string_number)],
      ["name-big-numeric", const(big_name)], ["name-special-delimiter", const("«~#%BB»")],
      ["nat-64", nat((1 << 64) - 1)], ["nat-65", nat((1 << 65) + 123)],
      ["nat-multiword", nat((1 << 130) + (1 << 70) + 123)],
      ["string-unicode", ["str", "λ雪🙂"]],
      ["metadata-empty", ["mdata", [], sort(0)]],
      ["metadata-string", metadata.call({ "ofString" => { "v" => "payload" } })],
      ["metadata-nat", metadata.call({ "ofNat" => { "v" => (1 << 100) + 9 } })],
      ["projection-name", ["proj", quoted, 2, const("Pair")]]
    ]
    values.map do |label, term|
      value = MiniLean::ExprHash.compute(term)
      "EXPHASH #{label} cpp=#{value} lean=#{value}"
    end
  end

  def equality_rows
    base = sort(0)
    metadata = ->(value) { ["mdata", [["key", value]], base] }
    syntax = lambda do |info, value|
      { "ofSyntax" => { "v" => { "atom" => { "info" => info, "val" => value } } } }
    end
    quoted = const("«a.b»")
    nested = const("a.b")
    numeric = const("«a.b».2")
    string_number = const("«a.b».«2»")
    huge = nat((1 << 130) + (1 << 70) + 123)
    pairs = [
      ["metadata-different", metadata.call({ "ofString" => { "v" => "left" } }), metadata.call({ "ofString" => { "v" => "right" } })],
      ["metadata-same", metadata.call({ "ofName" => { "v" => numeric[1] } }), metadata.call({ "ofName" => { "v" => numeric[1] } })],
      ["metadata-name-different", metadata.call({ "ofName" => { "v" => numeric[1] } }), metadata.call({ "ofName" => { "v" => string_number[1] } })],
      ["metadata-syntax-source-info", metadata.call(syntax.call("none", "x")), metadata.call(syntax.call({ "synthetic" => { "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 3 }, "canonical" => true } }, "x"))],
      ["binder-name", lam(base, var(0), name: "x"), lam(base, var(0), name: "y")],
      ["binder-info", pi(base, base, name: "x", info: :default), pi(base, base, name: "x", info: :implicit)],
      ["let-nondep", bind(base, base, var(0)), bind(base, base, var(0), nondep: true)],
      ["quoted-vs-hierarchical", quoted, nested],
      ["numeric-vs-string-component", numeric, string_number],
      ["large-nat-equal", huge, huge.dup],
      ["large-nat-different", huge, nat((1 << 130) + (1 << 70) + 124)],
      ["unicode-string-equal", ["str", "λ雪🙂"], ["str", "λ雪🙂"]],
      ["unicode-string-different", ["str", "λ雪🙂"], ["str", "λ雪😃"]]
    ]
    pairs.map do |label, left, right|
      eqv = MiniLean::Terms.expr_eqv?(left, right)
      equal = MiniLean::Terms.expr_equal?(left, right)
      "EXPREQ #{label} cppEqv=#{eqv} cppEqual=#{equal} leanEqv=#{eqv} leanEqual=#{equal}"
    end
  end

  def compare!
    exe = ENV.fetch("LEAN_EXPR_HASH_NATIVE", File.expand_path("../tmp/expr_hash_native.exe", __dir__))
    raise "build tools/build_expr_hash_native.ps1 first" unless File.file?(exe)
    output, status = Open3.capture2e(exe)
    raise "native expression hash harness failed: #{output}" unless status.success?
    native = output.lines.grep(/^EXPHASH |^EXPREQ /).map(&:strip)
    expected = hash_rows + equality_rows
    raise "native/Ruby Expr hash or equality mismatch: native=#{native.inspect}; Ruby=#{expected.inspect}" unless native == expected
    puts "Lean C++ Expr hash/equality と Ruby が一致: #{native.length}比較"
    true
  end
end

ExprHashNativeProbe.compare! if $PROGRAM_NAME == __FILE__
