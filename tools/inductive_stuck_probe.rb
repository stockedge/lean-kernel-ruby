# frozen_string_literal: true

require_relative "../lib/prelude"

module InductiveStuckProbe
  extend MiniLean::Terms
  module_function

  SENTINEL = nat(99).freeze

  def make_checker
    checker = MiniLean::Prelude.new
    checker.inductive({ "True" => [sort(0), { "True.intro" => const("True") }] })
    checker.inductive({ "KProof" => [sort(0), { "KProof.intro" => const("KProof") }] })
    checker.inductive({ "ProbeStruct" => [sort(1), { "ProbeStruct.mk" => pi(const("Nat"), const("ProbeStruct")) }] })
    checker.definition("majorAlias", const("Nat"), app(const("Nat.succ"), const("Nat.zero")))
    checker.definition("proofAlias", const("KProof"), const("KProof.intro"))
    checker.declare("proofAliasTrue", const("True"), const("True.intro"))
    checker.declare("probeStruct", const("ProbeStruct"))
    checker.declare("stuckNat", const("Nat"))
    checker
  end

  def nat_prefix
    app(const("Nat.rec", 1), lam(const("Nat"), const("Nat")), const("Nat.zero"),
        lam(const("Nat"), lam(const("Nat"), const("Nat.zero"))))
  end

  def measure(checker, term, expected_major)
    whnf_calls = 0
    called = false
    value = checker.inductive_is_stuck(term, whnf: lambda { |major|
      whnf_calls += 1
      checker.whnf(major)
    }) do |major|
      called = true
      major == expected_major ? SENTINEL : nil
    end
    state = value == SENTINEL ? 2 : value.nil? ? 0 : 3
    [(called ? 100 : 0) + whnf_calls * 10 + state, called]
  end

  def rows
    checker = make_checker
    rec = nat_prefix
    zero = const("Nat.zero")
    result = []
    cases = {
      ctor: [app(rec, zero), zero],
      alias: [app(rec, const("majorAlias")), nat(1)],
      extra: [app(rec, zero, const("Nat.succ"), nat(0)), zero],
      missing: [rec, nil],
      nonrec: [app(const("Nat.add"), nat(0), nat(0)), nil]
    }
    cases.each do |label, (term, expected)|
      result << "STUCK I #{label} #{measure(checker, term, expected).first}"
    end
    alias_term = app(rec, const("majorAlias"))
    [[:alias_literal, nat(1)],
     [:alias_constructor, app(const("Nat.succ"), zero)]].each do |label, expected|
      result << "IMAJOR I #{label} #{measure(checker, alias_term, expected).first}"
    end
    result << "IMAJOR I shape #{checker.whnf(const("majorAlias")) == nat(1) ? 1 : 0}"
    local_rows = checker.assuming(const("Nat"), name: "x") do |x|
      ["STUCK I local #{measure(checker, app(rec, x), x).first}"]
    end
    result.concat(local_rows)

    k_type = checker.find_constant("KProof.rec").type
    k_arity = checker.telescope(k_type) { |type| checker.whnf(type) }.first.size
    k_term = app(const("KProof.rec"), *Array.new(k_arity - 1) { nat(0) }, const("proofAlias"))
    whnf_calls = 0
    callback_called = false
    checker.inductive_is_stuck(k_term, whnf: lambda { |major|
      whnf_calls += 1
      checker.whnf(major)
    }) do |_major|
      callback_called = true
      SENTINEL
    end
    result << "STUCK I k #{whnf_calls * 10 + (callback_called ? 2 : 0)}"
    result.concat(whnf_rows(checker))
    result
  end

  def whnf_rows(checker)
    nat = const("Nat")
    zero = const("Nat.zero")
    rec = nat_prefix
    true_rec = app(const("True.rec", 1), lam(const("True"), nat), zero, const("proofAliasTrue"))
    struct_rec = app(const("ProbeStruct.rec", 1), lam(const("ProbeStruct"), nat),
                     lam(nat, var(0)), const("probeStruct"))
    cases = {
      ctor: [app(rec, zero), zero],
      alias: [app(rec, const("majorAlias")), zero],
      extra: [app(rec, zero, zero), app(zero, zero)],
      k: [true_rec, zero],
      eta: [struct_rec, proj("ProbeStruct", 0, const("probeStruct"))],
      "major-projection": [app(rec, proj("ProbeStruct", 0,
        app(const("ProbeStruct.mk"), nat(1)))), const("Nat.zero")],
      "stuck-projection": [app(rec, proj("ProbeStruct", 0, const("probeStruct"))),
        app(rec, proj("ProbeStruct", 0, const("probeStruct")))],
      stuck: [app(rec, const("stuckNat")), app(rec, const("stuckNat"))]
    }
    cases.map do |label, (term, expected)|
      "IWHNF #{label} #{checker.whnf(term) == expected}"
    end
  end
end

puts InductiveStuckProbe.rows if $PROGRAM_NAME == __FILE__
