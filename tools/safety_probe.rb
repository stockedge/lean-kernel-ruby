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

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "Safety.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^SAFETY /).map(&:strip)
    ruby = %i[safe partial unsafe].flat_map do |safety|
      cases(safety).map { |name, result| "SAFETY #{safety} #{name} #{result}" }
    end
    abort "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official.sort == ruby.sort
    puts official
  end
end

SafetyProbe.compare if $PROGRAM_NAME == __FILE__
