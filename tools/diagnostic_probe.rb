# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DiagnosticProbe
  extend MiniLean::Terms
  module_function

  def cases
    n = const("Nat")
    z = nat(0)
    f = ["fvar", :f]
    m = ["mvar", :m]
    {
      valid: [n, z], unknown: [n, const("Absent")], duplicate: [n, nil],
      mismatch: [n, n], meta: [n, m], free: [n, f], both: [n, app(f, m)],
      badHead: [n, app(z, z)], badType: [z, z], badLet: [n, bind(n, n, z)],
      badArg: [n, app(const("Nat.succ"), n)], badProj: [n, proj("Nat", 0, z)],
      loose: [n, var(0)], theorem: [n, z], arity: [n, const("Nat", 1)],
      universe: [sort(:u), n]
    }
  end

  def diagnose(label, type, value)
    k = MiniLean::Prelude.new
    if label == :theorem
      k.theorem("Probe", type, value)
    else
      k.declare(label == :duplicate ? "Nat" : "Probe", type, value)
    end
    :ok
  rescue MiniLean::Error => error
    error.kind
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "Diagnostics.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^DIAG /).map(&:strip)
    ruby = cases.map { |label, args| "DIAG #{label} #{diagnose(label, *args)}" }
    abort "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official.sort == ruby.sort
    puts official
  end
end

DiagnosticProbe.compare if $PROGRAM_NAME == __FILE__
