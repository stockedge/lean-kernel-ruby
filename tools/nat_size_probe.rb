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
      order = output.lines.grep(/^(ORDER|ARITY|STUCK) /).map(&:strip)
      abort "comparison order mismatch: #{order}" unless order == comparison_order(checker)
      puts order
      projection = output.lines.grep(/^PROJ /).map(&:strip)
      abort "projection mismatch: #{projection}" unless projection == [projection_case(checker)]
      puts projection
      expected_proofs = output.lines.grep(/^PROOF /).map(&:strip)
      abort "proof comparison mismatch" unless expected_proofs == proof_cases(checker)
      rows.each do |line|
        _, op, a, b, expected = line.strip.split(" ", 5)
        actual = outcome(checker, op, nat(Integer(a)), nat(Integer(b)))
        abort "#{bytes} bytes #{line.strip} Ruby #{actual}" unless actual.to_s == expected
      end
      puts "SIZE #{bytes} bytes #{rows.size} cases"
    end
  end

  def comparison_order(k)
    n = const("Nat")
    zero = nat(0)
    big = app(const("Nat.pow"), nat(2), nat(3))
    k.definition("ignoreBoth", pi(n, pi(n, n)), lam(n, lam(n, zero)))
    ignore = const("ignoreBoth")
    same = k.equal_terms?(app(ignore, big, zero), app(ignore, zero, nat(1)))
    forced = begin
      k.equal_terms?(app(ignore, zero, big), app(ignore, nat(1), zero))
      true
    rescue MiniLean::Error => e
      raise unless e.message.include?("LEAN_NAT_MAX_SIZE")
      false
    end
    major = app(lam(n, var(0)), k.declare("UnknownNat", n))
    step = lam(n, lam(n, var(0)))
    stuck = app(const("Nat.rec", 1), lam(n, n), zero, step, major)
    partial = app(ignore, big)
    full = app(ignore, zero, zero)
    arities = [[partial, full], [full, partial]].map do |a, b|
      k.kernel_is_def_eq?(a, b)
      "ARITY ok"
    rescue MiniLean::Error => e
      "ARITY #{e.kind} #{e.message}"
    end
    ["ORDER #{same} #{forced}", *arities, "STUCK #{k.whnf(stuck) == stuck}"]
  end

  # 数値演算が止まった後の挙動は、公式の再帰定義も読み込んで比較する。
  def evaluation_order(entries, bytes)
    ops = %w[Nat.add Nat.mul Nat.beq Nat.ble Nat.sub Nat.mod Nat.div Nat.pow]
    replay = ModuleReplay.new(entries, nat_max_bytes: bytes)
    results = replay.run(roots: ops)
    missing = ops.reject { |op| results.fetch(op).first == "checked" }
    unless missing.empty?
      failure = results.find { |_, (status, _)| status == "failed" }
      abort "missing Nat operations #{missing.join(', ')}; first failure #{failure.inspect}"
    end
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

  def projection_case(k)
    n = const("Nat")
    box = const("DelayBox")
    k.inductive({ "DelayBox" => [sort(1), { "DelayBox.mk" => pi(n, box) }] })
    big = app(const("Nat.pow"), nat(2), nat(3))
    initial = app(const("DelayBox.mk"), var(0))
    step = lam(n, lam(box, var(0)))
    body = app(const("Nat.rec", 1), lam(n, box), initial, step, big)
    k.definition("delayedBox", pi(n, box), lam(n, body))
    field = ->(arg) { proj("DelayBox", 0, app(const("delayedBox"), arg)) }
    left = field.call(nat(0))
    right = field.call(app(lam(n, var(0)), nat(0)))
    same = k.equal_terms?(left, right)
    begin
      k.whnf(left)
      "PROJ #{same} true"
    rescue MiniLean::Error => e
      raise unless e.message.include?("LEAN_NAT_MAX_SIZE")
      "PROJ #{same} false"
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

  def outcome(checker, op, a, b)
    if op == "literal"
      checker.infer(a)
    else
      checker.equal_terms?(app(const(op), a, b), nat(3))
    end
    "ok"
  rescue MiniLean::Error => e
    "#{e.kind} #{e.message}"
  end
end
