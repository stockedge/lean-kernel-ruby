# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DeltaEtaProbe
  extend MiniLean::Terms
  module_function

  def cases
    k = MiniLean::Prelude.new
    nat = const("Nat")
    zero = const("Nat.zero")
    succ_zero = app(const("Nat.succ"), zero)
    fn_type = pi(nat, nat)
    k.definition("EtaFnType", sort(1), fn_type, hint: 0)
    fn = k.declare("etaFn", const("EtaFnType"))
    eta = lam(nat, app(fn, var(0)))
    rows = [
      ["eta-type-alias", fn, eta], ["eta-type-alias-reverse", eta, fn],
      ["eta-bad-body", fn, lam(nat, zero)]
    ]
    k.definition("deltaLow", nat, zero, hint: 0)
    k.definition("deltaHigh", nat, succ_zero, hint: 1)
    rows.concat([["delta-height-forward", const("deltaLow"), const("deltaHigh")],
                 ["delta-height-reverse", const("deltaHigh"), const("deltaLow")]])
    k.definition("deltaSameHigh", nat, zero, hint: 1)
    rows << ["delta-same-value-height", const("deltaLow"), const("deltaSameHigh")]
    k.definition("deltaAbbrev", nat, zero, hint: :abbrev)
    rows << ["delta-abbrev", const("deltaAbbrev"), zero]
    k.definition("deltaOpaque", nat, zero, hint: :opaque)
    rows << ["delta-opaque", const("deltaOpaque"), zero]
    k.definition("deltaUniverse", sort([:succ, :u]), sort(:u), levels: [:u], hint: 0)
    rows << ["delta-universe-zero", const("deltaUniverse", 0), sort(0)]
    rows << ["delta-universe-one", const("deltaUniverse", 1), sort(1)]
    rows.map { |label, a, b| "DETAETA #{label} #{k.kernel_is_def_eq?(a, b)}" }
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "DeltaEta.lean"))
    abort output unless status.success?
    official = output.lines.grep(/^DETAETA /).map(&:strip)
    actual = cases
    abort "Lean #{official - actual}; Ruby #{actual - official}" unless official == actual
    puts actual
  end
end

DeltaEtaProbe.compare if $PROGRAM_NAME == __FILE__
