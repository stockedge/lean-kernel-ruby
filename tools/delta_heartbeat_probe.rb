# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DeltaHeartbeatProbe
  extend MiniLean::Terms
  module_function

  def status
    yield
    "ok"
  rescue MiniLean::Error => error
    error.kind.to_s
  end

  def add(env, member, limit: 500)
    Thread.new do
      Thread.current.report_on_exception = false
      env.add_decl_core(:mutual, max_heartbeats: limit, members: [member])
    end.value
  end

  def ruby_results
    results = {}
    env = MiniLean::Prelude.new
    alias_decl = { name: "DeltaProbe.alias", safety: :partial, type: sort(1), value: const("Nat") }
    env = add(env, alias_decl)
    results["finite"] = status do
      env = add(env, { name: "DeltaProbe.aliasUse", safety: :partial,
                       type: const("DeltaProbe.alias"), value: const("Nat.zero") })
    end

    env = MiniLean::Prelude.new
    loop_decl = { name: "DeltaProbe.loop", safety: :partial,
                  type: sort(1), value: const("DeltaProbe.loop") }
    env = add(env, loop_decl)
    results["partial-register"] = "ok"
    results["partial-cycle"] = status do
      env = add(env, { name: "DeltaProbe.use", safety: :partial,
                       type: const("DeltaProbe.loop"), value: const("Nat.zero") })
    end

    env = MiniLean::Prelude.new
    results["unsafe-register"] = status do
      env = add(env, { name: "DeltaProbe.unsafeLoop", safety: :unsafe,
                       type: sort(1), value: const("DeltaProbe.unsafeLoop") })
    end
    if results["unsafe-register"] == "ok"
      results["unsafe-cycle"] = status do
        env = add(env, { name: "DeltaProbe.unsafeUse", safety: :unsafe,
                         type: const("DeltaProbe.unsafeLoop"), value: const("Nat.zero") })
      end
    end
    results
  end

  def compare
    output, process = Open3.capture2e("lean", File.join(__dir__, "DeltaHeartbeat.lean"))
    abort output unless process.success?
    official = output.lines.filter_map do |line|
      match = line.strip.match(/\ADELTA ([\w-]+) ([\w-]+)\z/)
      [match[1], match[2]] if match
    end.to_h
    ruby = ruby_results
    abort "Lean: #{official.inspect}\nRuby: #{ruby.inspect}" unless official == ruby
    puts official.map { |name, result| "DELTA #{name} #{result}" }
  end
end

DeltaHeartbeatProbe.compare if $PROGRAM_NAME == __FILE__
