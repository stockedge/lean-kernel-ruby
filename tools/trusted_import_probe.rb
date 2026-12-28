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

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "TrustedImport.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^IMPORT /).map(&:strip)
    ruby = cases
    abort "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official == ruby
    puts official
  end
end

TrustedImportProbe.compare if $PROGRAM_NAME == __FILE__
