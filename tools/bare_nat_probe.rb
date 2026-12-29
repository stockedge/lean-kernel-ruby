# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module BareNatProbe
  extend MiniLean::Terms
  module_function

  def reduced(kernel, term)
    value = kernel.kernel_whnf(term)
    return "stuck" if value == term
    case value
    in ["nat", n] then n.to_s
    in ["const", name, []] then name
    else raise "unexpected reduction: #{value.inspect}"
    end
  end

  def bare_rows
    kernel = MiniLean::Checker.new
    names = %w[succ add sub mul pow div mod gcd land lor xor shiftLeft shiftRight beq ble]
    names.flat_map do |name|
      args = name == "succ" ? [nat(6)] : [nat(6), nat(2)]
      [[], [0]].map do |levels|
        term = app(const("Nat.#{name}", *levels), *args)
        "HEAD Nat.#{name} #{levels.length} #{reduced(kernel, term)}"
      end
    end
  end

  def axiom_rows
    kernel = MiniLean::Checker.new
    n = kernel.declare("Nat", sort(1))
    add = kernel.declare("Nat.add", pi(n, pi(n, n)))
    x = kernel.declare("x", n)
    sum = app(add, x, nat(2))
    rows = ["AXIOM x #{reduced(kernel, sum)}", "AXIOM 6 #{reduced(kernel, app(add, nat(6), nat(2)))}"]
    succ = kernel.declare("Nat.succ", pi(n, n))
    rows << "AXIOM equal #{kernel.kernel_is_def_eq?(sum, app(succ, app(succ, x)))}"
  end

  def claim_rows
    kernel = MiniLean::Checker.new
    n = kernel.declare("Nat", sort(1))
    add = kernel.declare("Nat.add", pi(n, pi(n, n)))
    succ = kernel.declare("Nat.succ", pi(n, n))
    x = kernel.declare("x", n)
    predicate = kernel.declare("P", pi(n, sort(0)))
    cases = { openZero: [x, 0, x], openSucc: [x, 2, app(succ, app(succ, x))],
              closed: [nat(6), 2, nat(8)], wrong: [nat(6), 2, nat(9)] }
    cases.map do |label, (lhs, rhs, target)|
      given = app(predicate, app(add, lhs, nat(rhs)))
      local = kernel.add_decl_core(:axiom, name: "h", type: given)
      local.add_decl_core(:theorem, name: "claim", type: app(predicate, target), value: const("h"))
      "CLAIM #{label} ok"
    rescue MiniLean::Error => e
      raise unless e.kind == :declTypeMismatch
      "CLAIM #{label} mismatch"
    end
  end

  def defined_addition_rows
    kernel = MiniLean::Prelude.new
    n = const("Nat")
    x = kernel.declare("x", n)
    plus = app(const("Nat.add"), x)
    succ = const("Nat.succ")
    step = lam(n, lam(n, app(succ, var(0))))
    iter = app(const("Nat.rec", 1), lam(n, n), x, step)
    cases = { partial: [plus, lam(n, app(iter, var(0)))], zero: [app(plus, nat(0)), x],
              two: [app(plus, nat(2)), app(succ, app(iter, nat(1)))], open: [app(plus, x), app(iter, x)] }
    cases.map do |label, (term, expected)|
      "ADDREC #{label} #{kernel.kernel_whnf(term) == expected}"
    end
  end

  def recursor_rows
    kernel = MiniLean::Checker.new
    n = const("Nat")
    kernel.inductive({ "Nat" => [sort(1), { "Nat.unit" => n }] })
    zero = kernel.declare("Nat.zero", n)
    cases = { literal: nat(0), explicit: zero, ctor: const("Nat.unit") }
    cases.map do |label, major|
      term = app(const("Nat.rec", 1), lam(n, n), nat(7), major)
      kernel.check(term, n)
      "NATREC #{label} #{reduced(kernel, term)}"
    end
  end

  def projection_rows
    kernel = MiniLean::Checker.new
    cases = { nat: proj("Nat", 0, nat(0)), str: proj("String", 0, string("")),
              other: proj("String", 0, nat(0)), max: proj("Nat", 2**63 - 1, nat(0)),
              large: proj("Nat", 2**63, nat(0)) }
    cases.map do |label, term|
      kernel.kernel_check(term)
      "BAREPROJ #{label} ok"
    rescue MiniLean::Error => error
      result = error.kind == :unknownConstant ? "missing #{error.details.fetch(:name)}" : error.kind
      "BAREPROJ #{label} #{result}"
    end
  end

  def compare
    out, status = Open3.capture2e("lean", "tools/BareNat.lean")
    abort out unless status.success?
    expected = out.lines.grep(/^(HEAD|AXIOM|CLAIM|ADDREC|NATREC|BAREPROJ) /).map(&:strip)
    actual = bare_rows + axiom_rows + claim_rows + defined_addition_rows + recursor_rows + projection_rows
    abort "expected 49 results" unless expected.size == 49 && actual.size == 49
    abort "unexpected addition head" unless expected.grep(/^ADDREC /).all? { |row| row.end_with?(" true") }
    expected.zip(actual).each { |lean, ruby| abort "#{lean} vs #{ruby}" unless lean == ruby }
    puts "Nat heads: #{actual.size} cases"
  end
end

BareNatProbe.compare if $PROGRAM_NAME == __FILE__
