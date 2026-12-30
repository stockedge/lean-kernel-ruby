# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module TrustedImportProbe
  extend MiniLean::Terms
  module_function

  def attempt
    yield
  rescue MiniLean::Error
    nil
  end

  def cases
    k = MiniLean::Prelude.new
    n = const("Nat")
    z = nat(0)
    name = "Imported"
    rows = []
    compare = lambda do |label, kind, data|
      normal = attempt { k.add_decl_core(kind, **data) }
      imported = attempt { k.add_decl_without_checking(kind, **data) }
      info = imported&.find_constant(name)
      rows << "IMPORT #{label} #{!!normal} #{!!imported} #{info&.value == z}"
    end
    compare.call("axiom", :axiom, name: name, type: z)
    compare.call("definition", :definition, name: name, type: n, value: n)
    compare.call("theorem", :theorem, name: name, type: n, value: z)
    compare.call("opaque", :opaque, name: name, type: n, value: n)
    { empty: [], safe: [z], mutual: [n], duplicate: [n, z] }.each do |label, bodies|
      safety = label == :safe ? :safe : :unsafe
      members = bodies.map { |body| { name: name, safety: safety, type: n, value: body } }
      compare.call(label, :mutual, members: members)
    end
    first = { name: name, safety: :unsafe, type: n, value: z }
    second = first.merge(name: "Next")
    compare.call("mixedSafety", :mutual, members: [first, second.merge(safety: :partial)])
    compare.call("mixedLevels", :mutual, members: [first, second.merge(levels: [:u])])
    compare.call("validGroup", :mutual, members: [first, second.merge(value: const(name))])
    { inductive: z, validInductive: sort(1) }.each do |label, type|
      families = { name => [type, {}] }
      compare.call(label, :inductive, families: families)
    end
    compare.call("quotient", :quotient, {})
    k = MiniLean::Checker.new
    compare.call("missingEq", :quotient, {})
    rows
  end

  def access_cases
    %i[unsafe partial].map do |safety|
      env = MiniLean::Prelude.new
      env.definition("HiddenNat", sort(1), const("Nat"), safety: safety, hint: 1)
      axiom = { name: "trustedX", type: const("HiddenNat") }
      direct = attempt { env.add_decl_core(:axiom, **axiom) }
      imported = env.add_decl_without_checking(:axiom, **axiom)
      checked = attempt do
        imported.add_decl_core(:definition, name: "Imported", type: const("Nat"), value: const("trustedX"))
      end
      "ACCESS #{safety} #{!!direct} #{!!checked}"
    end
  end

  def overwrite_cases
    env = MiniLean::Checker.new(module_names: ["Imported"])
    env.declare("x", sort(1))
    env.record_module_origin("x", 0, visibility: :full,
                             public_type: sort(1), internal_type: sort(1))
    env.declare("hidden", sort(1))
    env.record_module_origin("hidden", 0, visibility: :hidden)
    replaced = env.add_decl_without_checking(:axiom, name: "x", type: sort(2))
    hidden = replaced.add_decl_without_checking(:definition, name: "hidden", type: sort(2), value: nat(0))
    theorem_env = MiniLean::Checker.new(module_names: ["Imported"])
    theorem_env.declare("P", sort(0))
    claim = const("P")
    %w[p q r].each { |name| theorem_env.declare(name, claim) }
    theorem_env.theorem("t", claim, const("p"), alternatives: [const("q")], exported_alternative: 0)
    theorem_env.record_module_origin("t", 0, visibility: :full, public_type: claim, internal_type: claim)
    replaced_theorem = theorem_env.add_decl_without_checking(:theorem, name: "t", type: claim, value: const("r"))
    ["OVERWRITE #{env.find_constant('x') != nil} " \
     "#{replaced.find_constant('x').type == sort(2)} " \
     "#{replaced.module_name_for('x') == 'Imported'}",
     "OVERWRITE_METADATA #{hidden.exported_constant?('hidden')} " \
     "#{hidden.find_exported_constant('hidden')&.type == sort(2)}",
     "OVERWRITE_PROOF #{replaced_theorem.find_exported_constant('t')&.value == const('r')}"]
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "TrustedImport.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^(IMPORT|ACCESS) /).map(&:strip)
    replacement = out.lines.grep(/^OVERWRITE /).map(&:strip)
    view = out.lines.grep(/^OVERWRITE_VIEW /).map(&:strip)
    ruby = cases + access_cases
    abort "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official == ruby
    ruby_overwrite = overwrite_cases
    expected = ["OVERWRITE true true true", "OVERWRITE_METADATA true true", "OVERWRITE_PROOF true"]
    abort "Ruby overwrite mismatch: #{ruby_overwrite} != #{expected}" unless ruby_overwrite == expected
    unless replacement == [ruby_overwrite.first]
      abort "Lean/Ruby overwrite mismatch: #{replacement} != #{ruby_overwrite.first}"
    end
    expected_view = ["OVERWRITE_VIEW false true"]
    abort "Lean lookup mismatch: #{view} != #{expected_view}" unless view == expected_view
    puts ruby_overwrite
    puts official
    puts view
  end
end

TrustedImportProbe.compare if $PROGRAM_NAME == __FILE__
