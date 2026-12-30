# frozen_string_literal: true

require "json"
require "open3"
require_relative "../lib/prelude"

module InductivePayloadParityProbe
  extend MiniLean::Terms
  module_function

  def cases
    n = const("Nat")
    sort1 = sort(1)
    {
      "badFamilyResult" => { families: { "PayloadBadResult" => [nat(0), {}] } },
      "badFamilyResultIndex" => {
        families: { "PayloadBadResultIndex" => [pi(n, const("Nat.zero"), name: "i"), {}] }
      },
      "dependentParameterIndex" => {
        families: { "PayloadDependentIndex" => [pi(sort1, pi(var(0), const("Nat.zero"), name: "i"), name: "α"), {}] },
        parameters: 1
      },
      "dependentParameterChain" => {
        families: {
          "PayloadDependentChain" => [
            pi(n, pi(app(const("Fin"), var(0)), pi(app(const("Fin"), var(1)), const("Nat.zero"), name: "i"), name: "j"), name: "n"), {}
          ]
        },
        parameters: 2
      },
      "localResult" => {
        families: { "PayloadLocalResult" => [pi(n, var(0), name: "i"), {}] }
      },
      "badCtorResult" => {
        families: { "PayloadBadCtor" => [sort1, { "PayloadBadCtor.mk" => n }] }
      },
      "negativeOccurrence" => {
        families: { "PayloadNeg" => [sort1, { "PayloadNeg.mk" => pi(pi(const("PayloadNeg"), n), const("PayloadNeg")) }] }
      },
      "badUniformParameter" => {
        families: { "PayloadParam" => [pi(n, sort1), { "PayloadParam.mk" => app(const("PayloadParam"), const("Nat.zero")) }] },
        parameters: 1
      },
      "parameterMismatch" => {
        families: { "PayloadA" => [pi(n, sort1), {}], "PayloadB" => [pi(const("Bool"), sort1), {}] },
        parameters: 1
      },
      "tooManyParameters" => { families: { "PayloadTooMany" => [sort1, {}] }, parameters: 1 }
    }
  end

  def attempt(options)
    env = MiniLean::Prelude.new
    env.add_decl_core(:inductive, **options)
    ["ok", ""]
  rescue MiniLean::Error => error
    if error.kind == :typeExpected
      exception_env, entries, expr = error.kernel_arguments
      types = entries.map do |entry|
        if entry.type == const("Nat") then "Nat"
        elsif entry.type == sort(1) then "Sort1"
        elsif entries.first && entry.type == app(const("Fin"), entries.first.variable) then "FinFirst"
        elsif entries.first&.variable == entry.type then "first"
        elsif entries[1]&.variable == entry.type then "second"
        else "other"
        end
      end
      expr_shape = if expr == ["nat", 0] then "raw0"
                   elsif expr == const("Nat.zero") then "Nat.zero"
                   elsif entries.last&.variable == expr then "last"
                   else "other"
                   end
      payload = {
        "ctx" => entries.map { |entry| entry.name || "anonymous" },
        "ctxTypes" => types,
        "expr" => expr_shape,
        "envNat" => exception_env.contains_constant?("Nat"),
        "envFamilyAbsent" => exception_env.find_constant(options.fetch(:families).keys.first).nil?
      }
      [error.kind.to_s, payload]
    else
      [error.kind.to_s, error.kernel_arguments.fetch(0)]
    end
  end

  def rows
    cases.to_h { |label, options| [label, attempt(options)] }
  end

  def native_rows
    output, status = Open3.capture2e("lean", File.join(__dir__, "InductivePayloadParity.lean"))
    raise "official inductive payload probe failed: #{output}" unless status.success?

    parsed = output.lines.filter_map do |line|
      match = line.match(/^INDPAY (\S+) (\S+) (.+)$/)
      if match
        payload = JSON.parse(match[3])
        payload = JSON.parse(payload) if payload.is_a?(String) && payload.start_with?("{")
        [match[1], [match[2], payload]]
      end
    end
    raise "expected ten native inductive payload rows, got #{parsed.size}" unless parsed.size == 10
    parsed.to_h
  end

  def compare
    official = native_rows
    ruby = rows
    raise "inductive payload labels differ" unless official.keys.sort == ruby.keys.sort
    official.each do |label, expected|
      observed = ruby.fetch(label)
      raise "inductive payload mismatch at #{label}: Lean=#{expected} Ruby=#{observed}" unless observed == expected
      puts "INDPAY #{label} #{observed.first} #{observed.last}"
    end
  end
end

InductivePayloadParityProbe.compare if $PROGRAM_NAME == __FILE__
