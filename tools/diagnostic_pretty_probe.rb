# frozen_string_literal: true

require "json"
require "open3"
require_relative "../lib/prelude"

module DiagnosticPrettyProbe
  extend MiniLean::Terms
  module_function

  def ruby_messages
    n = const("Nat")
    zero = nat(0)
    one = nat(1)
    eq_nat = ->(left, right) { app(const("Eq", 1), n, left, right) }
    reflexive = eq_nat.call(var(0), var(0))
    level = [:max, :u, [:succ, :v]]
    alpha_type = sort(level)
    alpha_eq = app(const("Eq", [:succ, level]), alpha_type, var(0), var(0))
    types = {
      piNamedNondep: pi(n, eq_nat.call(zero, zero), name: "x"),
      piNamedFunction: pi(n, n, name: "x"),
      piTrue: pi(n, const("True"), name: "x"),
      piCustomPredicate: pi(n, app(const("PrettyNatProp"), var(0)), name: "x"),
      piAnonymousNondep: pi(n, eq_nat.call(zero, zero)),
      piDependent: pi(n, reflexive, name: "x"),
      piAnonymousDependent: pi(n, reflexive),
      piImplicit: pi(n, reflexive, name: "x", info: :implicit),
      piStrictImplicit: pi(n, reflexive, name: "x", info: :strictImplicit),
      piInstanceImplicit: pi(n, reflexive, name: "x", info: :instImplicit),
      piShadow: pi(n, pi(n, eq_nat.call(var(0), var(0)), name: "x", info: :implicit), name: "x"),
      piShadowOuterUse: pi(sort(1), pi(var(0), var(1), name: "x"), name: "x"),
      universeMixed: pi(alpha_type, alpha_eq, name: "α")
    }

    messages = types.to_h do |label, type|
      setup = case label
              when :piTrue then :true_prop
              when :piCustomPredicate then :custom_predicate
              end
      [label.to_s, declaration_message(type, levels: label == :universeMixed ? %i[u v] : [], setup: setup)]
    end
    messages["compoundApplicationHead"] = check_message(app(app(const("Nat.succ"), zero), one))
    messages["lambdaApplicationHead"] = check_message(app(app(lam(n, n, name: "x"), zero), one))
    messages["lambdaAnonymousHead"] = check_message(app(app(lam(n, var(0)), zero), one))
    {
      lambdaImplicitHead: :implicit,
      lambdaStrictImplicitHead: :strictImplicit,
      lambdaInstanceImplicitHead: :instImplicit
    }.each do |label, info|
      messages[label.to_s] = check_message(app(app(lam(n, n, name: "x", info: info), zero), one))
    end
    messages["letApplicationHead"] = check_message(app(app(bind(n, zero, n, name: "x"), zero), one))
    messages["compoundApplicationArgument"] = check_message(
      app(app(const("Nat.succ"), zero), app(const("Nat.succ"), zero))
    )
    messages
  end

  def declaration_message(type, levels: [], setup: nil)
    checker = MiniLean::Prelude.new
    checker.declare("True", sort(0)) if setup == :true_prop
    checker.declare("PrettyNatProp", pi(const("Nat"), sort(0))) if setup == :custom_predicate
    checker.add_decl_core(:definition, name: "PrettyProbe", levels: levels,
                          type: type, value: const("Nat"), hint: :opaque)
    raise "expected declaration mismatch"
  rescue MiniLean::Error => error
    error.official_message
  end

  def check_message(term)
    MiniLean::Prelude.new.kernel_check(term)
    raise "expected kernel check error"
  rescue MiniLean::Error => error
    error.official_message
  end

  def official_messages
    out, status = Open3.capture2("lean", File.join(__dir__, "DiagnosticPretty.lean"))
    abort out unless status.success?
    out.lines.grep(/^MESSAGE /).to_h do |line|
      _, label, json = line.chomp.split(" ", 3)
      [label, JSON.parse(json)]
    end
  end

  def compare
    official = official_messages
    ruby = ruby_messages
    unless official.sort == ruby.sort
      warn "Lean only: #{official.to_a - ruby.to_a}"
      warn "Ruby only: #{ruby.to_a - official.to_a}"
      abort "diagnostic pretty-print mismatch"
    end
    puts "OFFICIAL PRETTY MESSAGES #{official.size} cases"
  end
end

DiagnosticPrettyProbe.compare if $PROGRAM_NAME == __FILE__
