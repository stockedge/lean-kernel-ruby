# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"
require_relative "module_replay"

module NatSizeProbe
  extend MiniLean::Terms
  module_function

  def compare
    entries = ModuleReplay.merge_modules(ModuleReplay.export("Init.Core").first)
    [8, 16].each do |bytes|
      output, status = Open3.capture2e({ "LEAN_NAT_MAX_SIZE" => bytes.to_s }, "lean", "tools/NatSize.lean")
      abort output unless status.success?
      rows = output.lines.grep(/^SIZE /)
      abort "missing Nat size probes" unless rows.size == 17
      expected = output.lines.grep(/^(SHORT|PRED) /).map(&:strip)
      actual = evaluation_order(entries, bytes)
      abort "reduction order: #{expected} vs #{actual}" unless expected == actual
      puts actual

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

  # 数値演算が止まった後の挙動は、公式の再帰定義も読み込んで比較する。
  def evaluation_order(entries, bytes)
    ops = %w[Nat.add Nat.mul Nat.beq Nat.ble Nat.sub Nat.mod Nat.div Nat.pow]
    replay = ModuleReplay.new(entries, nat_max_bytes: bytes)
    results = replay.run(roots: ops)
    abort "missing Nat operations" unless ops.all? { |op| results.fetch(op).first == "checked" }
    k = replay.checker
    n = const("Nat")
    x = k.declare("UnknownNat", n)
    big = app(const("Nat.pow"), nat(2), nat(3))
    rows = ops.map do |op|
      k.whnf(app(const(op), x, big))
      "SHORT #{op} true"
    rescue MiniLean::Error => e
      raise unless e.message.include?("LEAN_NAT_MAX_SIZE")
      "SHORT #{op} false"
    end
    succ = const("Nat.succ")
    wrapped = app(lam(n, var(0)), big)
    rows << "PRED #{k.equal_terms?(app(succ, big), app(succ, wrapped))}"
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
