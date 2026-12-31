# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"
require_relative "../lib/budgeted_expr_equality"

module HeartbeatMetadataProbe
  module_function

  LABELS = {
    "metadata-missing-syntax-budget-10" => [10, :false, 9],
    "metadata-missing-syntax-budget-8" => [8, :exhausted, 7]
  }.freeze

  def term(name, syntax)
    body = ["mdata", { "probe" => { "ofSyntax" => { "v" => syntax } } }, ["sort", 0]]
    ["lam", ["sort", 0], body, name, "default"]
  end

  def ruby_rows
    LABELS.to_h do |label, (limit, expected, charge)|
      counter = MiniLean::Budget::Counter.new(0)
      result = MiniLean::BudgetedExprEquality.new(limit, compare_binder_info: true,
                                                   heartbeat_counter: counter).compare(
                                                     term("x", "missing"),
                                                     term("y", { "atom" => { "info" => "none", "val" => "x" } })
                                                   )
      observed = [result, counter.total]
      raise "Ruby result mismatch for #{label}: #{observed.inspect}" unless observed == [expected, charge]
      [label, [result, counter.total]]
    end
  end

  def native_rows
    exe = File.expand_path("../tmp/heartbeat_accounting_native.exe", __dir__)
    source = File.expand_path("HeartbeatAccountingNative.lean", __dir__)
    raise "build tools/build_heartbeat_accounting_native.ps1 first" unless File.file?(exe) && File.mtime(exe) >= File.mtime(source)

    output, status = Open3.capture2e({ "MINILEAN_HEARTBEAT_METADATA_ONLY" => "1" }, exe)
    raise "native metadata heartbeat probe failed (#{status.exitstatus}): #{output}" unless status.success?
    rows = output.lines.filter_map do |line|
      match = line.match(/^HB_NATIVE (\S+) (\d+)$/)
      next unless match

      packed = match[2].to_i
      result = { 0 => :false, 1 => :true, 2 => :exhausted }.fetch(packed & 0xff)
      [match[1], [result, packed >> 8]]
    end.to_h
    raise "native metadata rows differ: #{rows.keys.inspect}" unless rows.keys.sort == LABELS.keys.sort
    rows
  end

  def compare
    ruby = ruby_rows
    native = native_rows
    raise "heartbeat result mismatch: Lean=#{native.inspect}, Ruby=#{ruby.inspect}" unless native == ruby

    puts "Syntax.missing metadata の2境界が Lean と Ruby で一致 (budget 10: 9 units, budget 8: 7 units before exhaustion)"
  end
end

HeartbeatMetadataProbe.compare if $PROGRAM_NAME == __FILE__
