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

  def compare_heartbeats(checker, lines)
    expected = lines.grep(/^(SHARED|FRESH) /).map(&:strip)
    shared = Thread.new do
      [1, 1, 2, 4, 0, 5, 7].map do |limit|
        result = outcome do
          checker.add_decl_core(:axiom, name: "beatProbe", type: const("Nat"), max_heartbeats: limit)
        end
        "SHARED #{limit} #{result}"
      end
    end.value
    fresh = [0, 1, 15, 512, 8000].flat_map do |count|
      term = count.times.reduce(const("Nat.zero")) { |arg, _| app(const("Nat.succ"), arg) }
      [3 * count + 2, 3 * count + 3].map do |limit|
        result = Thread.new do
          outcome do
            checker.add_decl_core(:definition, name: "beatProbe", type: const("Nat"), value: term,
                                  hint: :opaque, max_rec_depth: 100_000, max_heartbeats: limit)
          end
        end.value
        "FRESH #{count} #{limit} #{result}"
      end
    end
    actual = shared + fresh
    abort "heartbeat mismatch: #{expected} vs #{actual}" unless actual == expected
    puts actual
  end

  def compare(source)
    generator = source[/^private partial def mkDeepNat .*?\n\n/m]
    abort "missing mkDeepNat" unless generator
    parts = ["import Lean.CoreM", "open Lean", generator, File.read("tools/Limits.lean", encoding: "UTF-8")]
    File.write("tmp/RunLimits.lean", parts.join("\n"), encoding: "UTF-8")
    lines = run("tmp/RunLimits.lean").lines
    rows = lines.grep(/^(DEPTH|BEATS|BINDER) /)
    abort "missing limit results" unless rows.size == 24
    checker = MiniLean::Prelude.new
    compare_heartbeats(checker, lines)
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
        checker.add_decl_core(:definition, name: "deep", type: type, value: term, hint: :opaque,
                              max_rec_depth: depth, max_heartbeats: beats)
      end
      abort "#{line.strip} Ruby: #{actual}" unless actual == expected
      puts line
    end

    # 上流の #guard_msgs と assert! が .interrupted を確認する。
    run("tmp/kernelInterrupt.lean")
    actual = outcome do
      checker.add_decl_core(:axiom, name: "test", type: const("Nat"), cancelled: -> { true })
    end
    abort "missing interruption" unless actual == "interrupt"
    puts "CANCEL interrupt"
  end
end
