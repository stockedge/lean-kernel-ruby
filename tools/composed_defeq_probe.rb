# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ComposedDefEqProbe
  extend MiniLean::Terms
  module_function

  def cases
    k = MiniLean::Prelude.new
    nat = const("Nat")
    zero = const("Nat.zero")
    one = app(const("Nat.succ"), zero)
    eq_type = ->(value) { app(const("Eq", 1), nat, value, value) }
    pred = lam(nat, app(const("Eq", 1), nat, var(0), var(0)), name: "n")
    subtype = app(const("Subtype", 1), nat, pred)
    mk = ->(value, proof) { app(const("Subtype.mk", 1), nat, pred, value, proof) }
    proofs = {
      "compoundProofA" => eq_type.call(zero),
      "compoundProofB" => eq_type.call(zero),
      "compoundProofC" => eq_type.call(one)
    }
    proofs.each do |name, type|
      k = k.add_decl_core(:axiom, name: name, type: type)
    end
    p_a = const("compoundProofA")
    p_b = const("compoundProofB")
    p_c = const("compoundProofC")
    low = mk.call(zero, p_a)
    same = mk.call(zero, p_b)
    different = mk.call(one, p_c)
    definitions = [
      ["compoundLow", low, 1], ["compoundSame", same, 7],
      ["compoundDiff", different, 7], ["compoundAbbrev", same, :abbrev],
      ["compoundOpaque", low, :opaque]
    ]
    definitions.each do |name, value, hint|
      k = k.add_decl_core(:definition, name: name, type: subtype, value: value, hint: hint)
    end
    values = [
      ["compoundLow", true], ["compoundSame", true], ["compoundDiff", false],
      ["compoundAbbrev", true], ["compoundOpaque", true]
    ]
    metadata = { "compound" => 11 }
    rows = []
    20.times do |seed|
      left_name, left_value = values.fetch(seed % values.length)
      right_name, right_value = values.fetch((seed * 2 + 2) % values.length)
      left = const(left_name)
      right = const(right_name)
      left = ["mdata", metadata, left] if seed.even?
      right = ["mdata", metadata, right] if (seed % 3).zero?
      rows << ["generated-#{seed}", left, right, left_value == right_value]

      witness = const(left_name)
      rebuilt = mk.call(proj("Subtype", 0, witness), proj("Subtype", 1, witness))
      subject = seed.even? ? ["mdata", metadata, witness] : witness
      eta = (seed % 4).zero? ? ["mdata", metadata, rebuilt] : rebuilt
      rows << ["eta-#{seed}", subject, eta, true]

      projected = proj("Subtype", 0, witness)
      rows << ["dependent-projection-#{seed}", projected, left_value ? zero : one, true]
      proof_projection = proj("Subtype", 1, witness)
      target_proof = if left_value
                       seed.even? ? p_a : p_b
                     else
                       p_c
                     end
      rows << ["proof-projection-#{seed}", proof_projection, target_proof, true]

      ctor_a = mk.call(zero, p_a)
      ctor_b = mk.call(zero, p_b)
      rows << ["metadata-proof-#{seed}", ["mdata", metadata, ctor_a],
               ["mdata", { "other" => true }, ctor_b], true]
    end
    rows.map do |label, left, right, expected|
      left_type = k.kernel_check(left)
      right_type = k.kernel_check(right)
      raise "fixture type mismatch: #{label}" unless k.kernel_is_def_eq?(left_type, right_type)
      actual = k.kernel_is_def_eq?(left, right)
      raise "unexpected Ruby result #{label}: #{actual}, expected #{expected}" unless actual == expected
      "COMPOSED #{label} #{actual}"
    end
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "DefEqComposed.lean"))
    abort output unless status.success?
    official = output.lines.grep(/^COMPOSED /).map(&:strip)
    actual = cases
    abort "Lean only: #{official - actual}; Ruby only: #{actual - official}" unless official == actual
    puts "COMPOSED_EQ #{actual.length} well-typed differential cases matched"
  end
end

ComposedDefEqProbe.compare if $PROGRAM_NAME == __FILE__
