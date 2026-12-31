# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module BinderTransformationsProbe
  extend MiniLean::Terms
  module_function

  def ruby_rows
    nat = const("Nat")
    f = const("f")
    a = const("A")
    b = const("B")
    anonymous = MiniLean::Names::StructuredName.anonymous
    underscore = MiniLean::Names::StructuredName.str(anonymous, "_")
    structured = MiniLean::Names::StructuredName.str(
      MiniLean::Names::StructuredName.str(anonymous, "outer"), "inner"
    )
    rows = {}

    lifted_input = lam(nat,
      pi(nat, app(f, var(2), var(1), var(0)), name: structured, info: :strictImplicit),
      name: anonymous, info: :implicit)
    lifted_expected = lam(nat,
      pi(nat, app(f, var(3), var(1), var(0)), name: structured, info: :strictImplicit),
      name: anonymous, info: :implicit)
    rows["lift-keeps-binder-metadata"] = shift(lifted_input, 1) == lifted_expected

    inst_input = lam(nat,
      pi(nat, app(f, var(3), var(2), var(1), var(0)), name: structured, info: :strictImplicit),
      name: anonymous, info: :implicit)
    inst_expected = lam(nat,
      pi(nat, app(f, b, a, var(1), var(0)), name: structured, info: :strictImplicit),
      name: anonymous, info: :implicit)
    rows["instantiate-keeps-binder-metadata"] = instantiate(inst_input, [a, b]) == inst_expected
    rev_expected = lam(nat,
      pi(nat, app(f, a, b, var(1), var(0)), name: structured, info: :strictImplicit),
      name: anonymous, info: :implicit)
    rows["instantiate-rev-keeps-binder-metadata"] = instantiate_rev(inst_input, [a, b]) == rev_expected

    x = ["fvar", :abstracted]
    abstract_input = lam(nat,
      pi(nat, app(f, x, var(1), var(0)), name: underscore, info: :strictImplicit),
      name: anonymous, info: :implicit)
    abstract_expected = lam(nat,
      pi(nat, app(f, var(2), var(1), var(0)), name: underscore, info: :strictImplicit),
      name: anonymous, info: :implicit)
    rows["abstract-keeps-binder-metadata"] = abstract(abstract_input, [x]) == abstract_expected

    beta_fn = lam(nat,
      lam(nat, app(f, var(1), var(0)), name: structured, info: :strictImplicit),
      name: anonymous, info: :implicit)
    beta_expected = lam(nat, app(f, a, var(0)), name: structured, info: :strictImplicit)
    rows["beta-keeps-inner-binder-metadata"] = MiniLean::Checker.new.kernel_whnf(app(beta_fn, a)) == beta_expected

    let_input = bind(nat, nat(0), app(f, var(2), var(0)), name: anonymous, nondep: true)
    let_expected = bind(nat, nat(0), app(f, var(3), var(0)), name: anonymous, nondep: true)
    rows["shift-keeps-nondep-let-metadata"] = shift(let_input, 1) == let_expected

    level_input = lam(sort(:u), var(0), name: structured, info: :implicit)
    level_expected = lam(sort(0), var(0), name: structured, info: :implicit)
    rows["level-substitution-keeps-binder-metadata"] = MiniLean::Levels.replace(level_input, u: 0) == level_expected
    rows
  end

  def native_rows
    output, status = Open3.capture2e("lean", "--run", File.join(__dir__, "BinderTransformations.lean"))
    raise "Lean binder transformation probe failed: #{output}" unless status.success?

    output.lines.filter_map do |line|
      match = line.match(/^BINDX (\S+) (true|false)$/)
      [match[1], match[2] == "true"] if match
    end.to_h
  end

  def compare
    official = native_rows
    ruby = ruby_rows
    raise "Lean/Ruby binder transformation labels differ: Lean=#{official.keys} Ruby=#{ruby.keys}" unless official.keys.sort == ruby.keys.sort
    official.each do |label, expected|
      actual = ruby.fetch(label)
      raise "Lean/Ruby binder transformation mismatch at #{label}: Lean=#{expected} Ruby=#{actual}" unless actual == expected
    end
    puts "Binder metadata transformations: #{official.size} Lean rows matched"
  end
end

BinderTransformationsProbe.compare if $PROGRAM_NAME == __FILE__
