# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ExprEqualityProbe
  module_function

  def pairs
    nat = ["const", "Nat", []]
    const = ->(name, levels = []) { ["const", name, levels] }
    lam = ->(name, info, body = ["var", 0]) { ["lam", nat, body, name, info] }
    pi = ->(name, info, body = ["var", 0]) { ["pi", nat, body, name, info] }
    let = ->(name, nondep = false, body = ["var", 0]) do
      term = ["let", nat, ["nat", 1], body, name]
      nondep ? [*term, true] : term
    end
    let_explicit = ->(name, nondep, body = ["var", 0]) { ["let", nat, ["nat", 1], body, name, nondep] }
    structured_x = MiniLean::Names::StructuredName.str(
      MiniLean::Names::StructuredName.str(MiniLean::Names::StructuredName.anonymous, "a"), "x"
    )
    structured_y = MiniLean::Names::StructuredName.str(
      MiniLean::Names::StructuredName.str(MiniLean::Names::StructuredName.anonymous, "a"), "y"
    )
    anonymous = MiniLean::Names::StructuredName.anonymous
    md = ->(data, body = nat) { ["mdata", data, body] }
    projection = ->(type, index, subject) { ["proj", type, index, subject] }
    {
      "binder-name" => [lam.call("x", "default"), lam.call("y", "default")],
      "binder-short-name" => [["lam", nat, ["var", 0]], lam.call("_", "default")],
      "pi-short-name" => [["pi", nat, ["var", 0]], pi.call("_", "default")],
      "binder-structured-name" => [lam.call(structured_x, "default"), lam.call(structured_y, "default")],
      "pi-structured-name" => [pi.call(structured_x, "default"), pi.call(structured_y, "default")],
      "binder-info" => [lam.call("x", "default"), lam.call("x", "implicit")],
      "binder-body" => [lam.call("x", "default"), lam.call("x", "default", ["var", 1])],
      "let-name" => [let.call("x"), let.call("y")],
      "let-name-six-false" => [let_explicit.call("x", false), let_explicit.call("y", false)],
      "let-name-six-true" => [let_explicit.call("x", true), let_explicit.call("y", true)],
      "let-structured-name-false" => [let_explicit.call(structured_x, false), let_explicit.call(structured_y, false)],
      "let-nondep" => [let.call("x"), let.call("x", true)],
      "let-body" => [let.call("x"), let.call("x", false, nat)],
      "let-short-name" => [["let", nat, ["nat", 1], ["var", 0]], let.call("_")],
      "let-default-false" => [let.call("x"), let_explicit.call("x", false)],
      "binder-anonymous-canonical" => [["lam", nat, ["var", 0]], lam.call(anonymous, "default")],
      "pi-anonymous-canonical" => [["pi", nat, ["var", 0]], pi.call(anonymous, "default")],
      "let-anonymous-canonical" => [["let", nat, ["nat", 1], ["var", 0]],
                                    let_explicit.call(anonymous, false)],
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
