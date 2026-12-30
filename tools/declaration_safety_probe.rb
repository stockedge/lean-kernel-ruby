# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module DeclarationSafetyProbe
  extend MiniLean::Terms
  module_function

  def run!
    output, status = Open3.capture2e("lean", File.join(__dir__, "declaration_safety_probe.lean"))
    raise "Lean declaration probe failed: #{output}" unless status.success?

    official = output.lines.grep(/^DECLADD /).map(&:strip)
    after_rows = after_cases
    expected_labels = cases.map(&:first) + after_rows.map { |line| line.split[1] }
    raise "incomplete Lean declaration output" unless official.map { |line| line.split[1] }.sort == expected_labels.sort

    ruby = cases.map do |label, names, operation|
      base = MiniLean::Checker.new(lean_nat: false)
      before = names.map { |name| base.contains_constant?(name) }
      accepted = false
      returned = base
      begin
        returned = operation.call(base)
        accepted = true
      rescue MiniLean::Error
        # add_decl_core returns a branch on success; failed branches must not mutate the base.
      end
      after_base = names.map { |name| base.contains_constant?(name) }
      raise "failed declaration changed base environment: #{label}" unless after_base == before
      after_names = names.map { |name| returned.contains_constant?(name) }
      "DECLADD #{label} #{accepted} #{before} #{after_names}"
    end
    ruby.concat(after_rows)
    raise "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official.sort == ruby.sort

    puts official
  end

  def cases
    type = sort(1)
    [
      ["safe_self", ["safeSelf"], ->(env) { env.add_decl_core(:definition, name: "safeSelf", type:, value: const("safeSelf")) }],
      ["unsafe_self", ["unsafeSelf"], ->(env) { env.add_decl_core(:definition, name: "unsafeSelf", type:, value: const("unsafeSelf"), safety: :unsafe) }],
      ["partial_self", ["partialSelf"], ->(env) { env.add_decl_core(:definition, name: "partialSelf", type:, value: const("partialSelf"), safety: :partial) }],
      ["partial_value", ["partialValue"], ->(env) { env.add_decl_core(:definition, name: "partialValue", type:, value: sort(0), safety: :partial) }],
      ["unsafe_opaque_self", ["opaqueSelf"], ->(env) { env.add_decl_core(:opaque, name: "opaqueSelf", type:, value: const("opaqueSelf"), safety: :unsafe) }],
      ["safe_opaque_value", ["opaqueValue"], ->(env) { env.add_decl_core(:opaque, name: "opaqueValue", type:, value: sort(0)) }],
      ["unsafe_opaque_value", ["unsafeOpaqueValue"], ->(env) { env.add_decl_core(:opaque, name: "unsafeOpaqueValue", type:, value: sort(0), safety: :unsafe) }],
      ["mutual_empty", [], ->(env) { env.add_decl_core(:mutual, members: []) }],
      ["mutual_safe", ["safeMember"], ->(env) { env.add_decl_core(:mutual, members: [{ name: "safeMember", type:, value: sort(0), safety: :safe }]) }],
      ["mutual_unsafe_pair", %w[mutualLeft mutualRight], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "mutualLeft", type:, value: const("mutualRight"), safety: :unsafe, levels: [], all: ["bogus"] },
          { name: "mutualRight", type:, value: const("mutualLeft"), safety: :unsafe, levels: [], all: [] }
        ])
      end],
      ["mutual_partial_self", ["partialMember"], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "partialMember", type:, value: const("partialMember"), safety: :partial, levels: [] }
        ])
      end],
      ["mutual_partial_pair", %w[partialLeft partialRight], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "partialLeft", type:, value: const("partialRight"), safety: :partial, levels: [], all: ["wrongGroup"] },
          { name: "partialRight", type:, value: const("partialLeft"), safety: :partial, levels: [], all: [] }
        ])
      end],
      ["mutual_mixed", %w[mixedUnsafe mixedPartial], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "mixedUnsafe", type:, value: sort(0), safety: :unsafe, levels: [] },
          { name: "mixedPartial", type:, value: sort(0), safety: :partial, levels: [] }
        ])
      end],
      ["mutual_duplicate", ["duplicateMember"], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "duplicateMember", type:, value: sort(0), safety: :unsafe, levels: [] },
          { name: "duplicateMember", type:, value: sort(0), safety: :partial, levels: [] }
        ])
      end],
      ["mutual_levels_mismatch", %w[levelLeft levelRight], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "levelLeft", type:, value: sort(0), safety: :unsafe, levels: [] },
          { name: "levelRight", type:, value: sort(0), safety: :unsafe, levels: [:u] }
        ])
      end],
      ["mutual_bad_body", %w[goodBeforeFailure badBodyMember], ->(env) do
        env.add_decl_core(:mutual, members: [
          { name: "goodBeforeFailure", type:, value: sort(0), safety: :unsafe, levels: [] },
          { name: "badBodyMember", type: sort(0), value: sort(0), safety: :unsafe, levels: [] }
        ])
      end],
      ["bad_all_single", ["badAll"], ->(env) do
        env.add_decl_core(:definition, name: "badAll", type:, value: sort(0), safety: :unsafe, all: ["notBadAll"])
      end]
    ]
  end

  def after_cases
    setup_unsafe = ->(env) { env.add_decl_core(:axiom, name: "unsafeSource", type: sort(1), safety: :unsafe) }
    setup_partial = ->(env) do
      env.add_decl_core(:mutual, members: [
        { name: "partialSource", type: sort(1), value: sort(0), safety: :partial, levels: [] }
      ])
    end
    operations = [
      ["safe_uses_unsafe_axiom", "safeUseUnsafe", setup_unsafe,
       ->(env) { env.add_decl_core(:definition, name: "safeUseUnsafe", type: sort(1), value: const("unsafeSource")) }],
      ["unsafe_uses_unsafe_axiom", "unsafeUseUnsafe", setup_unsafe,
       ->(env) { env.add_decl_core(:definition, name: "unsafeUseUnsafe", type: sort(1), value: const("unsafeSource"), safety: :unsafe) }],
      ["partial_uses_unsafe_axiom", "partialUseUnsafe", setup_unsafe,
       ->(env) { env.add_decl_core(:definition, name: "partialUseUnsafe", type: sort(1), value: const("unsafeSource"), safety: :partial) }],
      ["unsafe_opaque_uses_unsafe_axiom", "opaqueUseUnsafe", setup_unsafe,
       ->(env) { env.add_decl_core(:opaque, name: "opaqueUseUnsafe", type: sort(1), value: const("unsafeSource"), safety: :unsafe) }],
      ["safe_uses_partial", "safeUsePartial", setup_partial,
       ->(env) { env.add_decl_core(:definition, name: "safeUsePartial", type: sort(1), value: const("partialSource")) }],
      ["partial_uses_partial", "partialUsePartial", setup_partial,
       ->(env) { env.add_decl_core(:definition, name: "partialUsePartial", type: sort(1), value: const("partialSource"), safety: :partial) }],
      ["unsafe_uses_partial", "unsafeUsePartial", setup_partial,
       ->(env) { env.add_decl_core(:definition, name: "unsafeUsePartial", type: sort(1), value: const("partialSource"), safety: :unsafe) }]
    ]
    operations.map do |label, name, setup, operation|
      base = MiniLean::Checker.new(lean_nat: false)
      base = setup.call(base)
      accepted = false
      returned = base
      begin
        returned = operation.call(base)
        accepted = true
      rescue MiniLean::Error
        # A failed addition leaves the branch's predecessor unchanged.
      end
      "DECLADD #{label} #{accepted} [false] [#{returned.contains_constant?(name)}]"
    end
  end
end

DeclarationSafetyProbe.run! if $PROGRAM_NAME == __FILE__
