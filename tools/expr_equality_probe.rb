# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ExprEqualityProbe
  module_function

  def pairs
    nat = ["const", "Nat", []]
    const = ->(name, levels = []) { ["const", name, levels] }
    lam = ->(name, info, body = ["var", 0]) { ["lam", nat, body, name, info] }
    let = ->(name, nondep = false, body = ["var", 0]) do
      term = ["let", nat, ["nat", 1], body, name]
      nondep ? [*term, true] : term
    end
    md = ->(data, body = nat) { ["mdata", data, body] }
    projection = ->(type, index, subject) { ["proj", type, index, subject] }
    {
      "binder-name" => [lam.call("x", "default"), lam.call("y", "default")],
      "binder-info" => [lam.call("x", "default"), lam.call("x", "implicit")],
      "binder-body" => [lam.call("x", "default"), lam.call("x", "default", ["var", 1])],
      "let-name" => [let.call("x"), let.call("y")],
      "let-nondep" => [let.call("x"), let.call("x", true)],
      "let-body" => [let.call("x"), let.call("x", false, nat)],
      "let-short-name" => [["let", nat, ["nat", 1], ["var", 0]], let.call("_")],
      "mdata-same" => [md.call({ "k" => 1 }), md.call({ "k" => 1 })],
      "mdata-representation" => [md.call({ "k" => 1 }), md.call([["k", 1]])],
      "mdata-map-order" => [md.call({ "k" => 1, "b" => true }), md.call({ "b" => true, "k" => 1 })],
      "mdata-value" => [md.call({ "k" => 1 }), md.call({ "k" => 2 })],
      "mdata-body" => [md.call({ "k" => 1 }), md.call({ "k" => 1 }, const.call("Bool"))],
      "projection-sname" => [projection.call("Pair", 0, const.call("p")), projection.call("Other", 0, const.call("p"))],
      "projection-index" => [projection.call("Pair", 0, const.call("p")), projection.call("Pair", 1, const.call("p"))],
      "projection-subject" => [projection.call("Pair", 0, const.call("p")), projection.call("Pair", 0, const.call("q"))],
      "level" => [["sort", :u], ["sort", :v]],
      "same-level" => [["sort", [:succ, :u]], ["sort", [:succ, :u]]],
      "const-level" => [const.call("C", [:u]), const.call("C", [:v])],
      "app-assoc" => [["app", ["app", const.call("f"), const.call("a")], const.call("b")],
                      ["app", const.call("f"), const.call("a")]]
    }
  end

  def compare
    output, process = Open3.capture2e("lean", File.join(__dir__, "ExprEquality.lean"))
    abort output unless process.success?
    official = output.lines.filter_map do |line|
      match = line.match(/^EXPREQ (\S+) (true|false) (true|false)$/)
      [match[1], [match[2] == "true", match[3] == "true"]] if match
    end.to_h
    ruby = pairs.transform_values do |left, right|
      [MiniLean::Terms.expr_eqv?(left, right), MiniLean::Terms.expr_equal?(left, right)]
    end
    abort "Lean: #{official.inspect}\nRuby: #{ruby.inspect}" unless official == ruby
    puts official.map { |name, (eqv, equal)| "EXPREQ #{name} #{eqv} #{equal}" }
  end
end

ExprEqualityProbe.compare if $PROGRAM_NAME == __FILE__
