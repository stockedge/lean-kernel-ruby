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
    compare = lambda do |label, kind, data, &checked|
      normal = attempt { k.extend_environment(&checked) }
      imported = attempt { k.add_decl_without_checking(kind, **data) }
      info = attempt { imported&.constant_info(name, include_opaque: true) }
      rows << "IMPORT #{label} #{!!normal} #{!!imported} #{info&.value == z}"
    end
    compare.call("axiom", :axiom, name: name, type: z) { |e| e.declare(name, z) }
    compare.call("definition", :definition, name: name, type: n, value: n) { |e| e.definition(name, n, n) }
    compare.call("theorem", :theorem, name: name, type: n, value: z) { |e| e.theorem(name, n, z) }
    compare.call("opaque", :opaque, name: name, type: n, value: n) { |e| e.declare(name, n, n, opaque: true) }
    { empty: [], safe: [z], mutual: [n], duplicate: [n, z] }.each do |label, bodies|
      safety = label == :safe ? :safe : :unsafe
      members = bodies.map { |body| { name: name, safety: safety, type: n, value: body } }
      compare.call(label, :mutual, members: members) do |e|
        e.mutual(bodies.map { |body| [name, [n, body]] }, safety: safety)
      end
    end
    { inductive: z, validInductive: sort(1) }.each do |label, type|
      families = { name => [type, {}] }
      compare.call(label, :inductive, families: families) { |e| e.inductive(families) }
    end
    compare.call("quotient", :quotient, {}) { |e| e.install_quotient(include_sound: false) }
    k = MiniLean::Checker.new
    compare.call("missingEq", :quotient, {}) { |e| e.install_quotient(include_sound: false) }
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
