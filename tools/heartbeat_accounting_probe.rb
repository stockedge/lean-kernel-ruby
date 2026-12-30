# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"
require_relative "../lib/budgeted_expr_equality"

module HeartbeatAccountingProbe
  module_function

  def lambda(body, name = "x") = ["lam", ["sort", 0], body, name, "default"]

  def cases
    [
      ["binder-budget-1", lambda(["var", 0], "x"), lambda(["var", 0], "y"), 1, 1],
      ["binder-budget-0", lambda(["var", 0], "x"), lambda(["var", 0], "y"), 0, 0],
      ["nested-budget-1", ["app", ["const", "f", []], lambda(["var", 0], "x")],
       ["app", ["const", "f", []], lambda(["var", 0], "y")], 1, 1],
      ["hash-budget-0", ["app", ["const", "f", []], ["const", "A", []]],
       ["app", ["const", "f", []], ["const", "B", []]], 0, 0]
    ]
  end

  def ruby_rows
    budgeted = ruby_rows_budgeted.to_h { |label, result, charged| [label, [result, charged]] }
    ordinary = Thread.new do
      pairs = {
        "ordinary-binder" => [lambda(["var", 0], "x"), lambda(["var", 0], "y")],
        "ordinary-nested" => [["app", ["const", "f", []], lambda(["var", 0], "x")],
                               ["app", ["const", "f", []], lambda(["var", 0], "y")]],
        "ordinary-hash" => [["app", ["const", "f", []], ["const", "A", []]],
                            ["app", ["const", "f", []], ["const", "B", []]]]
      }
      pairs.to_h do |label, (left, right)|
        before = MiniLean::Budget.explicit_counter.total
        equal = MiniLean::Terms.expr_equal?(left, right)
        after = MiniLean::Budget.explicit_counter.total
        [label, [equal ? "true" : "false", (after - before) & MiniLean::Budget::USIZE_MAX]]
      end
    end.value
    budgeted.merge(ordinary)
  end

  def ruby_rows_budgeted
    cases.map do |label, left, right, limit, expected_charge|
      counter = MiniLean::Budget::Counter.new(0)
      result = MiniLean::BudgetedExprEquality.new(limit, compare_binder_info: true,
                                                   heartbeat_counter: counter).compare(left, right)
      status = { true: "true", false: "false", exhausted: "undef" }.fetch(result)
      raise "Ruby charge mismatch for #{label}: #{counter.total}, expected #{expected_charge}" unless counter.total == expected_charge
      [label, status, counter.total]
    end
  end

  def compare
    exe = File.expand_path("../tmp/heartbeat_accounting_native.exe", __dir__)
    unless File.file?(exe)
      raise "native probe is missing; build with tools/build_heartbeat_accounting_native.ps1 and Lean 4.37.1/libc++ headers"
    end
    output, status = Open3.capture2e(exe)
    raise "native heartbeat probe failed (#{status.exitstatus}): #{output}" unless status.success?
    official = output.lines.filter_map do |line|
      match = line.match(/^HB_NATIVE (\S+) (\d+)$/)
      next unless match
      packed = match[2].to_i
      [match[1], [{ 0 => "false", 1 => "true", 2 => "undef" }.fetch(packed & 0xff), packed >> 8]]
    end.to_h
    ruby = ruby_rows
    raise "official heartbeat probe labels differ: #{official.keys} vs #{ruby.keys}" unless official.keys.sort == ruby.keys.sort
    official.each do |label, (result, delta)|
      ruby_result, charged = ruby.fetch(label)
      raise "result mismatch for #{label}: Lean=#{result}, Ruby=#{ruby_result}" unless result == ruby_result
      raise "heartbeat mismatch for #{label}: Lean=#{delta}, Ruby=#{charged}" unless delta == charged
      puts "HB_NATIVE #{label} #{result} delta=#{delta}"
    end
  end
end

HeartbeatAccountingProbe.compare if $PROGRAM_NAME == __FILE__
