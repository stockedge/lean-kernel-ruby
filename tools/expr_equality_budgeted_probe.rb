# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ExprEqualityBudgetedProbe
  module_function

  def cases
    lam = ->(name) { ["lam", ["sort", 0], ["var", 0], name, "default"] }
    shared_fn = ["const", "f", []]
    shared_left = lam.call("x")
    shared_right = lam.call("p")
    shared_l = ["app", ["app", shared_fn, shared_left], shared_left]
    shared_r = ["app", ["app", shared_fn, shared_right], shared_right]
    unshared_l = ["app", ["app", shared_fn, lam.call("x")], lam.call("y")]
    unshared_r = ["app", ["app", shared_fn, lam.call("p")], lam.call("q")]
    shared_string = +"é"

    [
      ["shared-3", :eqv, shared_l, shared_r, 3],
      ["unshared-3", :eqv, unshared_l, unshared_r, 3],
      ["unshared-4", :eqv, unshared_l, unshared_r, 4],
      ["binder-name-0", :equal, lam.call("x"), lam.call("y"), 0],
      ["binder-name-1", :equal, lam.call("x"), lam.call("y"), 1],
      ["string-literal-1", :equal, ["str", shared_string], ["str", shared_string], 1],
      ["string-literal-2", :equal, ["str", shared_string], ["str", shared_string], 2],
      ["string-literal-different-0", :equal, ["str", shared_string], ["str", +"ø"], 0],
      ["nested-hash-mismatch-0", :eqv,
       ["app", ["const", "f", []], ["const", "A", []]],
       ["app", ["const", "f", []], ["const", "B", []]], 0],
      ["universe-hash-mismatch-0", :eqv, ["const", "C", [:u]], ["const", "C", [:v]], 0]
    ]
  end

  def ruby_result(relation, left, right, budget)
    value = if relation == :equal
              MiniLean::Terms.expr_equal_budgeted(left, right, budget)
            else
              MiniLean::Terms.expr_eqv_budgeted(left, right, budget)
            end
    { true: "true", false: "false", exhausted: "undef" }.fetch(value)
  end

  def compare
    lean_file = File.join(__dir__, "expr_equality_budgeted_probe.lean")
    output, process = Open3.capture2e("lean", "--run", lean_file)
    abort output unless process.success?
    official = output.lines.filter_map do |line|
      match = line.match(/^EXPREQ_BUDGET (\S+) (true|false|undef)$/)
      [match[1], match[2]] if match
    end.to_h
    ruby = cases.to_h do |label, relation, left, right, budget|
      [label, ruby_result(relation, left, right, budget)]
    end
    abort "Lean: #{official.inspect}\nRuby: #{ruby.inspect}" unless official == ruby
    official.each { |label, result| puts "EXPREQ_BUDGET #{label} #{result}" }
  end
end

ExprEqualityBudgetedProbe.compare if $PROGRAM_NAME == __FILE__
