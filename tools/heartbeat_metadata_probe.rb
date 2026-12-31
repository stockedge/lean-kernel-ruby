# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"
require_relative "../lib/budgeted_expr_equality"

module HeartbeatMetadataProbe
  module_function

  CASES = {
    "metadata-missing-syntax-budget-10" => [10, "missing", { "atom" => { "info" => "none", "val" => "x" } }],
    "metadata-missing-syntax-budget-8" => [8, "missing", { "atom" => { "info" => "none", "val" => "x" } }],
    "metadata-name-str" => [500,
      { "node" => { "info" => "none", "kind" => { "str" => { "pre" => "anonymous", "str" => "x" } }, "args" => [] } },
      { "node" => { "info" => "none", "kind" => { "str" => { "pre" => "anonymous", "str" => "y" } }, "args" => [] } }],
    "metadata-source-info" => [500,
      { "atom" => { "info" => { "synthetic" => { "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 4 }, "canonical" => true } }, "val" => "x" } },
      { "atom" => { "info" => { "synthetic" => { "pos" => { "byteIdx" => 2 }, "endPos" => { "byteIdx" => 5 }, "canonical" => true } }, "val" => "x" } }],
    "metadata-name-num" => [500,
      { "node" => { "info" => "none", "kind" => { "num" => { "pre" => "anonymous", "i" => 18_446_744_073_709_551_616 } }, "args" => [] } },
      { "node" => { "info" => "none", "kind" => { "num" => { "pre" => "anonymous", "i" => 18_446_744_073_709_551_617 } }, "args" => [] }}],
    "metadata-nested-array" => [500,
      { "node" => { "info" => "none", "kind" => { "str" => { "pre" => "anonymous", "str" => "outer" } }, "args" => [
        { "node" => { "info" => "none", "kind" => { "str" => { "pre" => "anonymous", "str" => "inner" } }, "args" => [
          { "atom" => { "info" => "none", "val" => "a" } }] } },
        { "atom" => { "info" => "none", "val" => "b" } }] } },
      { "node" => { "info" => "none", "kind" => { "str" => { "pre" => "anonymous", "str" => "outer" } }, "args" => [
        { "node" => { "info" => "none", "kind" => { "str" => { "pre" => "anonymous", "str" => "inner" } }, "args" => [
          { "atom" => { "info" => "none", "val" => "a" } }] } },
        { "atom" => { "info" => "none", "val" => "c" } }] } }],
    "metadata-source-root-budget-16" => [16,
      { "atom" => { "info" => "none", "val" => "é" } },
      { "atom" => { "info" => { "synthetic" => { "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 4 }, "canonical" => true } }, "val" => "é" } }, :root],
    "metadata-source-root-budget-17" => [17,
      { "atom" => { "info" => "none", "val" => "é" } },
      { "atom" => { "info" => { "synthetic" => { "pos" => { "byteIdx" => 1 }, "endPos" => { "byteIdx" => 4 }, "canonical" => true } }, "val" => "é" } }, :root],
    "metadata-distinct-missing-budget-2" => [2, "missing", "missing", :root],
    "metadata-distinct-missing-budget-3" => [3, "missing", "missing", :root],
    "metadata-distinct-missing-budget-4" => [4, "missing", "missing", :root],
    "metadata-distinct-missing-budget-5" => [5, "missing", "missing", :root],
    "metadata-shared-expression-budget-0" => [0, "missing", "missing", :shared]
  }.freeze

  def term(name, syntax, root: false)
    key = root ? "key" : "probe"
    body = ["mdata", { key => { "ofSyntax" => { "v" => syntax } } }, ["sort", 0]]
    root ? body : ["lam", ["sort", 0], body, name, "default"]
  end

  def shared_term(payload)
    ["mdata", { "probe" => payload }, ["sort", 0]]
  end

  def ruby_rows
    CASES.to_h do |label, (limit, left_syntax, right_syntax, mode, expected_result)|
      counter = MiniLean::Budget::Counter.new(0)
      shared_payload = { "ofSyntax" => { "v" => left_syntax } } if mode == :shared
      left = mode == :shared ? shared_term(shared_payload) : term("x", left_syntax, root: mode == :root)
      right = mode == :shared ? left : term("y", right_syntax, root: mode == :root)
      result = MiniLean::BudgetedExprEquality.new(limit, compare_binder_info: true,
                                                   heartbeat_counter: counter).compare(left, right)
      raise "Ruby result mismatch for #{label}: #{result.inspect}" if expected_result && result != expected_result
      [label, [result, counter.total]]
    end
  end

  def native_rows
    exe = File.expand_path("../tmp/heartbeat_accounting_native.exe", __dir__)
    source = File.expand_path("HeartbeatAccountingNative.lean", __dir__)
    raise "build tools/build_heartbeat_accounting_native.ps1 first" unless File.file?(exe) && File.mtime(exe) >= File.mtime(source)

    output, status = Open3.capture2e({ "MINILEAN_HEARTBEAT_METADATA_ONLY" => "1" }, exe)
    raise "native metadata heartbeat probe failed (#{status.exitstatus}): #{output}" unless status.success?
    raise "native wrapper did not create distinct DataValue objects" unless output.include?("HB_META distinct-missing-pointer true")
    rows = output.lines.filter_map do |line|
      match = line.match(/^HB_NATIVE (\S+) (\d+)$/)
      next unless match

      packed = match[2].to_i
      result = { 0 => :false, 1 => :true, 2 => :exhausted }.fetch(packed & 0xff)
      [match[1], [result, packed >> 8]]
    end.to_h
    raise "native metadata rows differ: #{rows.keys.inspect}" unless rows.keys.sort == CASES.keys.sort
    rows
  end

  def compare
    ruby = ruby_rows
    native = native_rows
    raise "heartbeat result mismatch: Lean=#{native.inspect}, Ruby=#{ruby.inspect}" unless native == ruby

    puts "Syntax / Name / SourceInfo metadata の比較結果と課金量が Lean と Ruby で一致"
  end
end

HeartbeatMetadataProbe.compare if $PROGRAM_NAME == __FILE__
