# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module SafetyProbe
  extend MiniLean::Terms
  module_function

  def accepted?
    yield
    true
  rescue MiniLean::Error
    false
  end

  def cases(safety)
    k = MiniLean::Prelude.new
    ty = ["ProbeTy", [sort(1), const("Nat")]]
    x = ["ProbeX", [const("ProbeTy"), nat(3)]]
    identity = lam(const("ProbeTy"), var(0))
    use = ["ProbeUse", [const("Nat"), app(identity, nat(3))]]
    self_ref = ["ProbeSelf", [const("Nat"), const("ProbeSelf")]]
    groups = { single: [ty], header: [ty, x], forward: [use, ty],
               self: [self_ref], duplicate: [ty, ty] }
    results = groups.transform_values do |group|
      accepted? { MiniLean::Prelude.new.mutual(group, safety: safety) }
    end
    results[:singleSelf] = accepted? { k.definition("ProbeSelf", *self_ref.last, safety: safety) }
    results[:singleClosed] = accepted? { k.definition("Closed", *ty.last, safety: safety) }
    return results if safety == :safe

    k.mutual([ty], safety: safety)
    ref = const("ProbeTy")
    results[:check] = accepted? { k.kernel_check(ref) }
    results[:whnf] = k.kernel_whnf(ref) == const("Nat")
    results[:equal] = k.kernel_is_def_eq_guarded?(ref, const("Nat"))
    results[:reverse] = k.kernel_is_def_eq_guarded?(const("Nat"), ref)
    results[:unsafeAxiom] = accepted? { k.unsafe_axiom("A", [], ref) }
    results[:opaqueType] = accepted? { k.unsafe_opaque("O1", [], ref, nat(0)) }
    results[:opaqueBody] = accepted? { k.unsafe_opaque("O2", [], sort(1), ref) }
    results[:opaqueClosed] = accepted? { k.unsafe_opaque("O3", [], sort(1), const("Nat")) }
    results[:singleRef] = accepted? { k.definition("SingleX", *x.last, safety: safety) }
    results[:conversion] = accepted? { k.mutual([x], safety: safety) }
    %i[safe partial unsafe].each do |mode|
      name = "ProbeY_#{mode}"
      results[mode] = accepted? do
        if mode == :safe
          k.declare(name, sort(1), const("ProbeTy"))
        else
          k.mutual({ name => [sort(1), const("ProbeTy")] }, safety: mode)
        end
      end
    end
    results
  end

  def family_cases(unsafe)
    t = const("TreeProbe")
    n = const("Nat")
    install = lambda do |k, field, result|
      cases = { "TreeProbe.mk" => pi(field, result) }
      k.inductive({ "TreeProbe" => [sort(1), cases] }, unsafe: unsafe)
    end
    results = {
      negative: accepted? { install.call(MiniLean::Prelude.new, pi(t, n), t) },
      wrongResult: accepted? { install.call(MiniLean::Prelude.new, n, n) },
      largeField: accepted? { install.call(MiniLean::Prelude.new, sort(1), t) }
    }
    results[:differentParam] = accepted? do
      ctor_type = pi(n, pi(app(t, nat(0)), app(t, var(1))))
      family = [pi(n, sort(1)), { "TreeProbe.mk" => ctor_type }]
      MiniLean::Prelude.new.inductive({ "TreeProbe" => family }, parameters: 1, unsafe: unsafe)
    end
    k = MiniLean::Prelude.new
    install.call(k, n, t)
    ctor = const("TreeProbe.mk")
    results[:missingField] = accepted? { k.kernel_check(proj("TreeProbe", 1, var(0)), [t]) }
    { localField: var(0), directField: app(ctor, nat(1)) }.each do |label, subject|
      results[label] = accepted? do
        raise "wrong field type" unless k.kernel_check(proj("TreeProbe", 0, subject), [t]) == n
      end
    end
    rec_type = k.forall(pi(t, sort(1))) do |motive|
      branch = k.forall(n) { |x| app(motive, app(ctor, x)) }
      pi(branch, k.forall(t) { |x| app(motive, x) })
    end
    constants = { type: [sort(1), t], ctor: [pi(n, t), ctor], rec: [rec_type, const("TreeProbe.rec", 1)] }
    constants.each do |label, (type, value)|
      %i[safe unsafe].each do |mode|
        key = "#{label}#{mode.capitalize}"
        results[key] = accepted? { k.definition("User#{key}", type, value, safety: mode) }
      end
    end
    results
  end

  def inductive_names
    k = MiniLean::Checker.new
    family = ->(name, *ctors) { [name, [sort(1), ctors.map { |ctor| [ctor, const(name)] }]] }
    a = family.call("ProbeA", "shared")
    groups = {
      same: [family.call("ProbeA", "shared", "shared")],
      cross: [a, family.call("ProbeB", "shared")], family: [a, a],
      rec: [family.call("ProbeA", "ProbeA.rec")], valid: [a, family.call("ProbeB", "otherCtor")]
    }
    groups.map do |label, families|
      k.add_decl_core(:inductive, families: families)
      "SAFETY names #{label} ok"
    rescue MiniLean::Error => error
      detail = error.kind == :alreadyDeclared ? error.details.fetch(:name) : error.message
      "SAFETY names #{label} #{error.kind} #{detail}"
    end
  end

  def mutual_errors
    k = MiniLean::Prelude.new
    a = { name: "Group.a", safety: :unsafe, type: const("Nat"), value: nat(0) }
    levels = a.merge(levels: [:u])
    groups = {
      empty: [], safe: [a.merge(safety: :safe)], duplicate: [a, a],
      levels: [a, levels], safety: [a, levels.merge(safety: :partial)],
      bodyLast: [a.merge(value: const("Missing")), a]
    }
    groups.map do |label, members|
      k.add_decl_core(:mutual, members: members)
      raise "unexpected mutual success: #{label}"
    rescue MiniLean::Error => error
      raise unless error.kind == :other
      "SAFETY mutual #{label} #{error.message}"
    end
  end

  def long_alias
    k = MiniLean::Prelude.new
    n = const("Nat")
    fn = pi(n, n)
    value = lam(n, var(0))
    entries = Array.new(10_001) do |i|
      name = "AliasProbe.#{i}"
      entry = [name, [fn, value]]
      value = const(name)
      entry
    end
    k.mutual(entries.reverse, safety: :unsafe)
    k.kernel_whnf(app(value, nat(7))) == nat(7)
  end

  def repeated_alias
    k = MiniLean::Checker.new(lean_nat: true)
    n = const("Nat")
    k.inductive({ "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n) }] })
    identity = k.definition("AliasProbe.0", pi(n, n), lam(n, var(0)), safety: :unsafe)
    nested = 10_002.times.reduce(nat(7)) { |body, _| app(identity, body) }
    k.kernel_whnf(nested) == nat(7)
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "Safety.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^SAFETY /).map(&:strip)
    abort "missing mutual diagnostics" unless official.grep(/^SAFETY mutual /).size == 6
    ruby = %i[safe partial unsafe].flat_map do |safety|
      cases(safety).map { |name, result| "SAFETY #{safety} #{name} #{result}" }
    end
    %i[safe unsafe].each do |mode|
      family_cases(mode == :unsafe).each { |name, result| ruby << "SAFETY #{mode} #{name} #{result}" }
    end
    ruby.concat(mutual_errors)
    ruby.concat(inductive_names)
    ruby << "SAFETY alias long #{long_alias}"
    ruby << "SAFETY alias repeated #{repeated_alias}"
    abort "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official.sort == ruby.sort
    puts official
  end
end

SafetyProbe.compare if $PROGRAM_NAME == __FILE__
