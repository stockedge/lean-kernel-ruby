# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module LimitProbe
  extend MiniLean::Terms
  module_function

  def run(path)
    output, status = Open3.capture2e("lean", path)
    abort output unless status.success?
    output
  end

  def outcome
    yield
    "ok"
  rescue MiniLean::DepthExceeded
    "depth"
  rescue MiniLean::HeartbeatExceeded
    "timeout"
  rescue MiniLean::Interrupted
    "interrupt"
  end

  def compare(source)
    generator = source[/^private partial def mkDeepNat .*?\n\n/m]
    abort "missing mkDeepNat" unless generator
    parts = ["import Lean.CoreM", "open Lean", generator, File.read("tools/Limits.lean", encoding: "UTF-8")]
    File.write("tmp/RunLimits.lean", parts.join("\n"), encoding: "UTF-8")
    rows = run("tmp/RunLimits.lean").lines.grep(/^(DEPTH|BEATS|BINDER) /)
    abort "missing limit results" unless rows.size == 24
    checker = MiniLean::Prelude.new
    rows.each do |line|
      kind, count, limit, expected = line.split
      type = const("Nat")
      if kind == "BINDER"
        term = var(Integer(count) - 1)
        Integer(count).times do
          type = pi(const("Nat"), type)
          term = lam(const("Nat"), term)
        end
      else
        term = const("Nat.zero")
        Integer(count).times { term = app(const("Nat.succ"), term) }
      end
      depth = kind == "BEATS" ? 100_000 : Integer(limit)
      beats = kind == "BEATS" ? Integer(limit) : 0
      actual = outcome do
        checker.with_limits(max_rec_depth: depth, max_heartbeats: beats) do
          checker.declare("deep#{kind}_#{count}_#{limit}", type, term, hint: :opaque)
        end
      end
      abort "#{line.strip} Ruby: #{actual}" unless actual == expected
      puts line
    end

    # 上流の #guard_msgs と assert! が .interrupted を確認する。
    run("tmp/kernelInterrupt.lean")
    actual = outcome do
      checker.with_limits(cancelled: -> { true }) { checker.declare("test", const("Nat")) }
    end
    abort "missing interruption" unless actual == "interrupt"
    puts "CANCEL interrupt"
  end
end
