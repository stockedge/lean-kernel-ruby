# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module KernelEnvironmentQueryProbe
  extend MiniLean::Terms
  module_function

  def run!
    lean_file = File.expand_path("kernel_environment_query_probe.lean", __dir__)
    output, error, status = Open3.capture3("lake", "env", "lean", lean_file,
                                           chdir: File.expand_path("..", __dir__))
    raise "Lean probe failed:\n#{error}#{output}" unless status.success?

    official = output.lines.filter_map do |line|
      next unless line.start_with?("KENV ")

      label, values = line.delete_prefix("KENV ").split(" ", 2)
      [label, values.split.to_h { |pair| pair.split("=", 2) }]
    end.to_h
    raise "Lean probe output omitted labeled rows: #{output}" unless official.keys.sort == %w[ctor private safe]

    env = MiniLean::Prelude.new
    n = const("Nat")
    env.definition("safeLocal", n, const("Nat.zero"))
    env.add_decl_core(:opaque, name: "opaqueLocal", type: n, value: const("Nat.zero"))
    env.definition("unsafeLocal", n, const("Nat.zero"), safety: :unsafe)
    env.definition("partialLocal", n, const("Nat.zero"), safety: :partial)
    proposition = app(const("Eq", 1), n, const("Nat.zero"), const("Nat.zero"))
    env.theorem("proofLocal", proposition, app(const("Eq.refl", 1), n, const("Nat.zero")))
    env.declare("axiomLocal", n)

    private_name, private_result = official.fetch("private").fetch("privateInternal").split(":", 2)
    raise "Lean did not resolve the private declaration's internal name" unless private_result == "true"
    env.definition(private_name, n, const("Nat.zero"))

    ruby = {
      "ctor" => {
        "Nat.zero" => env.constructor?("Nat.zero"),
        "Nat.succ" => env.constructor?("Nat.succ"),
        "Nat.add" => env.constructor?("Nat.add"),
        "missing" => env.constructor?("missing")
      },
      "safe" => {
        "Nat.add" => env.safe_definition?("Nat.add"),
        "Nat.zero" => env.safe_definition?("Nat.zero"),
        "Nat.rec" => env.safe_definition?("Nat.rec"),
        "safeLocal" => env.safe_definition?("safeLocal"),
        "opaqueLocal" => env.safe_definition?("opaqueLocal"),
        "unsafeLocal" => env.safe_definition?("unsafeLocal"),
        "partialLocal" => env.safe_definition?("partialLocal"),
        "proofLocal" => env.safe_definition?("proofLocal"),
        "axiomLocal" => env.safe_definition?("axiomLocal"),
        "privateRaw" => env.safe_definition?("privateLocal"),
        "missing" => env.safe_definition?("missing")
      }
    }
    official.each do |label, values|
      next if label == "private"

      normalized = values.transform_values do |value|
        raise "invalid Lean boolean in #{label}: #{value.inspect}" unless %w[true false].include?(value)

        value == "true"
      end
      raise "#{label} differs: Lean=#{normalized.inspect}, Ruby=#{ruby.fetch(label).inspect}" unless ruby.fetch(label) == normalized
    end
    raise "internal private name differs" unless env.safe_definition?(private_name)

    puts "KENV-COMPARE OK: #{ruby.fetch('ctor').size} constructor checks, #{ruby.fetch('safe').size} safe-definition checks; private raw name=false, internal=#{private_name}=true"
  end
end

KernelEnvironmentQueryProbe.run! if $PROGRAM_NAME == __FILE__
