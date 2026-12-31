# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module TrustedReimportProbe
  module_function

  def replay_order(env, names)
    names.map { |name| env.constant_info(name) }.reduce(env) do |current, info|
      current.add_constant_info(info)
    end
  end

  def ruby_rows
    terms = Object.new.extend(MiniLean::Terms)
    env = MiniLean::Prelude.new
    nat = terms.const("Nat")
    pair = terms.const("EnvAddReplay.Pair")
    pair_env = env.add_decl_core(:inductive, families: {
      "EnvAddReplay.Pair" => [terms.sort(1), {
        "EnvAddReplay.Pair.mk" => terms.pi(nat, terms.pi(nat, pair))
      }]
    }).add_decl_core(:axiom, name: "EnvAddReplay.neutralPair", type: pair)
    pair_projection = terms.proj("EnvAddReplay.Pair", 0,
                                terms.app(terms.const("EnvAddReplay.Pair.mk"), terms.nat(7), terms.nat(8)))
    pair_eta = terms.app(terms.const("EnvAddReplay.Pair.rec", 1),
                         terms.lam(pair, nat),
                         terms.lam(nat, terms.lam(nat, terms.var(1))),
                         terms.const("EnvAddReplay.neutralPair"))
    expected_eta = terms.proj("EnvAddReplay.Pair", 0, terms.const("EnvAddReplay.neutralPair"))
    pair_orders = [%w[EnvAddReplay.Pair EnvAddReplay.Pair.mk EnvAddReplay.Pair.rec],
                   %w[EnvAddReplay.Pair.rec EnvAddReplay.Pair.mk EnvAddReplay.Pair]]
    pair_results = pair_orders.map do |order|
      imported = replay_order(pair_env, order)
      [imported.whnf(pair_eta) == expected_eta,
       imported.whnf(pair_projection) == terms.nat(7)]
    end

    ix = terms.const("EnvAddReplay.Ix")
    ix_env = env.add_decl_core(:inductive, families: {
      "EnvAddReplay.Ix" => [terms.pi(nat, terms.sort(1)), {
        "EnvAddReplay.Ix.zero" => terms.app(ix, terms.nat(0)),
        "EnvAddReplay.Ix.step" => terms.pi(nat,
          terms.pi(terms.app(ix, terms.var(0)),
                   terms.app(ix, terms.app(terms.const("Nat.succ"), terms.var(1)))))
      }]
    })
    motive = terms.lam(nat, terms.lam(terms.app(ix, terms.var(0)), nat))
    step = terms.lam(nat, terms.lam(terms.app(ix, terms.var(0)),
      terms.lam(nat, terms.app(terms.const("Nat.succ"), terms.var(0)))))
    indexed = terms.app(terms.const("EnvAddReplay.Ix.rec", 1), motive, terms.nat(0), step,
      terms.nat(0), terms.app(terms.const("EnvAddReplay.Ix.step"), terms.nat(0),
        terms.const("EnvAddReplay.Ix.zero")))
    ix_orders = [%w[EnvAddReplay.Ix EnvAddReplay.Ix.zero EnvAddReplay.Ix.step EnvAddReplay.Ix.rec],
                 %w[EnvAddReplay.Ix.rec EnvAddReplay.Ix.step EnvAddReplay.Ix.zero EnvAddReplay.Ix]]
    ix_results = ix_orders.map { |order| replay_order(ix_env, order).whnf(indexed) == terms.nat(1) }

    relation = terms.pi(nat, terms.pi(nat, terms.sort(0)))
    quotient_value = terms.app(terms.const("Quot.mk", 1), nat, relation, terms.nat(7))
    quotient = terms.app(terms.const("Quot.lift", 1, 1), nat, relation, nat,
      terms.lam(nat, terms.var(0)), terms.const("Nat.zero"), quotient_value)
    quotient_orders = [%w[Quot Quot.mk Quot.lift Quot.ind], %w[Quot.ind Quot.lift Quot.mk Quot]]
    quotient_results = quotient_orders.map do |order|
      replay_order(env, order).whnf(quotient) == terms.nat(7)
    end

    [
      "TRUSTEDREPLAY pair-eta #{pair_results.all? { |result| result[0] }}",
      "TRUSTEDREPLAY pair-projection #{pair_results.all? { |result| result[1] }}",
      "TRUSTEDREPLAY indexed-rec #{ix_results.all?}",
      "TRUSTEDREPLAY quotient-lift #{quotient_results.all?}"
    ]
  end

  def compare!
    output, status = Open3.capture2e("lean", "--run", "tools/TrustedReimport.lean")
    raise "official trusted re-import probe failed: #{output}" unless status.success?
    native = output.lines.grep(/^TRUSTEDREPLAY (pair-eta|pair-projection|indexed-rec|quotient-lift) /).map(&:strip)
    ruby = ruby_rows
    raise "Lean/Ruby trusted re-import mismatch\nLean: #{native.inspect}\nRuby: #{ruby.inspect}" unless native == ruby

    puts "Lean Kernel.Environment.replay と Ruby の射影・η・添字付き再帰・商型簡約が #{native.length} 項目で一致"
    true
  end
end

TrustedReimportProbe.compare! if $PROGRAM_NAME == __FILE__
