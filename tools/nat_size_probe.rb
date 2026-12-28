# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module NatSizeProbe
  extend MiniLean::Terms
  module_function

  def compare
    [8, 16].each do |bytes|
      output, status = Open3.capture2e({ "LEAN_NAT_MAX_SIZE" => bytes.to_s }, "lean", "tools/NatSize.lean")
      abort output unless status.success?
      rows = output.lines.grep(/^SIZE /)
      abort "missing Nat size probes" unless rows.size == 17

      checker = MiniLean::Prelude.new(nat_max_bytes: bytes)
      expected_proofs = output.lines.grep(/^PROOF /).map(&:strip)
      abort "proof comparison mismatch" unless expected_proofs == proof_cases(checker)
      rows.each do |line|
        _, op, a, b, expected = line.split
        actual = accepted?(checker, op, nat(Integer(a)), nat(Integer(b)))
        abort "#{bytes} bytes #{line.strip} Ruby #{actual}" unless actual.to_s == expected
      end
      puts "SIZE #{bytes} bytes #{rows.size} cases"
    end
  end

  def proof_cases(checker)
    n = const("Nat")
    prop = app(const("Eq", 1), n, nat(0), nat(0))
    refl = ->(i) { app(const("Eq.refl", 1), n, nat(i)) }
    step = lam(n, lam(prop, var(0)))
    big = app(const("Nat.pow"), nat(2), nat(3))
    proof = app(const("Nat.rec", 0), lam(n, prop), refl.call(0), step, big)
    checker.check(proof, prop)
    [0, 1].map { |i| "PROOF #{i} #{checker.equal_terms?(proof, refl.call(i))}" }
  end

  def accepted?(checker, op, a, b)
    if op == "literal"
      checker.infer(a)
    else
      checker.equal_terms?(app(const(op), a, b), nat(3))
    end
    true
  rescue MiniLean::Error => e
    raise unless e.message.match?(/LEAN_NAT_MAX_SIZE|count exceeds UInt32/)
    false
  end
end
