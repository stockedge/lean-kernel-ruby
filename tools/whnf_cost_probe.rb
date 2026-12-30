# frozen_string_literal: true

require_relative "module_replay"
require "open3"

module WhnfCostProbe
  extend MiniLean::Terms
  module_function

  OPERATIONS = %w[Nat.add Nat.mul Nat.sub Nat.pow Nat.div Nat.mod Nat.beq Nat.ble
                  Nat.gcd Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight].freeze

  def cases
    n = const("Nat")
    id = lam(n, var(0), name: "x")
    z, one = nat(0), nat(1)
    succ = ->(x) { app(const("Nat.succ"), x) }
    add = ->(x, y) { app(const("Nat.add"), x, y) }
    let_id = ->(x) { bind(n, x, var(0), name: "x") }
    beta = ->(x) { app(id, x) }
    pair = app(const("CostPair.mk"), beta[one], z)
    first = proj("CostPair", 0, pair)
    rec = app(const("Nat.rec", 1), lam(n, n), z, lam(n, lam(n, succ[var(0)])))
    twice = ->(x) { app(const("costDouble"), x) }
    run = ->(x) { app(rec, x) }
    read_pair = app(const("CostPair.rec", 1), lam(const("CostPair"), n), lam(n, lam(n, add[var(1), var(0)])), pair)
    renamed = app(lam(n, var(0), name: "y"), one)
    implicit_id = app(lam(n, var(0), name: "x", info: :implicit), one)
    renamed_let = bind(n, one, var(0), name: "y")
    x = const("neutral")
    extra = {}
    OPERATIONS.each do |op|
      extra[:"#{op}L"] = app(const(op), x, one)
      extra[:"#{op}R"] = app(const(op), one, x)
      extra[:"#{op}Z"] = app(const(op), x, z)
    end
    extra.merge({
      raw: one,
      rename: add[beta[one], renamed], implicit: add[beta[one], implicit_id],
      letName: add[let_id[one], renamed_let], recName: add[run[beta[one]], run[renamed]],
      delta: twice[beta[one]], multi: twice[twice[one]], pair: read_pair,
      recPair: run[read_pair], recTwice: run[twice[one]], recRec: run[run[beta[one]]],
      shareRec: add[run[beta[one]], run[one]], shareDelta: add[twice[one], twice[one]],
      shareLet: add[let_id[beta[one]], beta[one]], recAdd: run[add[beta[one], beta[one]]],
      id: id, beta: beta[z], nested: beta[let_id[beta[z]]],
      shared: add[beta[one], beta[one]], first: first, both: add[first, first],
      annotation: beta[["mdata", {}, beta[z]]], rec: app(rec, nat(4)),
      recSucc: app(rec, succ[beta[one]]), recLet: app(rec, let_id[beta[one]]), recProj: app(rec, first)
    })
  end

  def environments(rows)
    # 開いた項では演算の本体まで展開されるため、公式の宣言を検査して使う。
    replay = ModuleReplay.from_export(rows, steps: 2_000_000)
    checked = replay.checked_branch(roots: OPERATIONS, allowed_axioms: %w[propext Classical.choice])
    visible = checked.imported_environment
    checker = checked.checker
    n = const("Nat")
    visible.declare("neutral", n)
    checker.inductive({ "CostPair" => [sort(1), { "CostPair.mk" => pi(n, pi(n, const("CostPair"))) }] })
    checker.declare("neutral", n)
    checker.definition("costId", pi(n, n), lam(n, var(0)))
    x = app(const("costId"), var(0))
    checker.definition("costDouble", pi(n, n), lam(n, app(const("Nat.add"), x, x)))
    [checker, visible]
  end

  # 上限 0 は無制限。使用済み 1 のカウンタで残り 0 も表現する。
  def fits?(checker, expr, remaining)
    counter = MiniLean::Budget::Counter.new(1)
    checker.with_limits(max_heartbeats: remaining + 1, counter: counter) do
      checker.kernel_whnf(expr)
      true
    end
  rescue MiniLean::HeartbeatExceeded
    false
  end

  def compare(rows = ModuleReplay.export("Init.Data.Nat").first)
    out, status = Open3.capture2e("lean", File.join(__dir__, "WhnfCost.lean"))
    raise out unless status.success?
    checker, visible = environments(rows)
    inputs = cases
    compare_costs(checker, inputs, out.lines.grep(/^WHNFCOST /))
    arithmetic = inputs.select { |label, _| label.to_s.start_with?("Nat.") }
    compare_costs(visible, arithmetic, out.lines.grep(/^IMPORTED /))
  end

  def compare_costs(checker, inputs, lines)
    costs = lines.map do |line|
      _, name, amount = line.split
      [name.to_sym, Integer(amount)]
    end
    raise "missing or duplicate measurement" unless costs.map(&:first) == inputs.keys

    costs.each do |name, limit|
      expr = inputs.fetch(name)
      checker.kernel_check(expr)
      used = checker.with_limits do |budget|
        checker.kernel_whnf(expr)
        budget.steps
      end
      raise "#{name}: Lean #{limit}, Ruby #{used}" unless used == limit
      raise "#{name}: rejected at limit" unless fits?(checker, expr, limit)
      raise "#{name}: accepted below limit" if limit.positive? && fits?(checker, expr, limit - 1)
    end
    puts lines
  end
end

WhnfCostProbe.compare if $PROGRAM_NAME == __FILE__
