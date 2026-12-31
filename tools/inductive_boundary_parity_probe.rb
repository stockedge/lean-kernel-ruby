# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module InductiveBoundaryParityProbe
  extend MiniLean::Terms
  module_function

  def family(name, type, ctors = {}) = [name, [type, ctors]]

  def cases
    n = const("Nat")
    b = const("Bool")
    s0 = sort(0)
    s1 = sort(1)
    unary = family("IBoundUnary", pi(n, s1), { "IBoundUnary.mk" => pi(n, app(const("IBoundUnary"), var(0))) })
    index = family("IBoundIndex", pi(n, s1), { "IBoundIndex.mk" => app(const("IBoundIndex"), const("Nat.zero")) })
    dependent_index = family("IBoundDependent", pi(n, pi(app(const("Fin"), var(0)), s1)), {
      "IBoundDependent.mk" => pi(n, pi(app(const("Fin"), var(0)), app(const("IBoundDependent"), var(1), var(0))))
    })
    dependent_params = family("IBoundTwoParams", pi(n, pi(app(const("Fin"), var(0)), pi(app(const("Fin"), var(1)), s1))), {
      "IBoundTwoParams.mk" => pi(n, pi(app(const("Fin"), var(0)),
        pi(app(const("Fin"), var(1)), app(const("IBoundTwoParams"), var(2), var(1), var(0)))))
    })
    mutual_a = family("IBoundMutualA", pi(n, s1), { "IBoundMutualA.mk" => pi(n, app(const("IBoundMutualA"), var(0))) })
    mutual_b = family("IBoundMutualB", pi(n, s1), { "IBoundMutualB.mk" => pi(n, app(const("IBoundMutualB"), var(0))) })
    level_u = family("IBoundLevel", pi(sort(:u), sort(:u)), {
      "IBoundLevel.mk" => pi(sort(:u), app(const("IBoundLevel", :u), var(0)))
    })
    negative = family("IBoundNegative", s1, {
      "IBoundNegative.mk" => pi(pi(const("IBoundNegative"), n), const("IBoundNegative"))
    })
    wrong_parameter = family("IBoundWrongParameter", pi(n, s1), {
      "IBoundWrongParameter.mk" => app(const("IBoundWrongParameter"), const("Nat.zero"))
    })
    bad_constructor = family("IBoundBadCtor", s1, { "IBoundBadCtor.mk" => n })
    nested_positive = family("IBoundNestedPositive", s1, {
      "IBoundNestedPositive.mk" => pi(app(const("List", 0), const("IBoundNestedPositive")), const("IBoundNestedPositive"))
    })
    nested_negative = family("IBoundNestedNegative", s1, {
      "IBoundNestedNegative.mk" => pi(pi(const("IBoundNestedNegative"), n), const("IBoundNestedNegative"))
    })
    recursive_index = family("IBoundRecursiveIndex", pi(s1, s1), {
      "IBoundRecursiveIndex.mk" => pi(s1, pi(app(const("IBoundRecursiveIndex"), var(0)),
        app(const("IBoundRecursiveIndex"), app(const("IBoundRecursiveIndex"), var(0)))))
    })
    field_universe_too_large = family("IBoundFieldUniverse", s1, {
      "IBoundFieldUniverse.mk" => pi(sort(2), const("IBoundFieldUniverse"))
    })
    prop_field_universe = family("IBoundPropFieldUniverse", sort(0), {
      "IBoundPropFieldUniverse.mk" => pi(sort(2), const("IBoundPropFieldUniverse"))
    })
    imax_zero_field_universe = family("IBoundIMaxZeroField", sort([:imax, :u, 0]), {
      "IBoundIMaxZeroField.mk" => pi(sort(2), const("IBoundIMaxZeroField", :u))
    })
    recursive_universe_mismatch = family("IBoundRecursiveUniverse", pi(sort(:u), sort(:u)), {
      "IBoundRecursiveUniverse.mk" => pi(sort(:u), app(const("IBoundRecursiveUniverse", [:succ, :u]), var(0)))
    })
    cross_mutual = [
      family("IBoundCrossA", s1, { "IBoundCrossA.mk" => pi(const("IBoundCrossB"), const("IBoundCrossA")) }),
      family("IBoundCrossB", s1, { "IBoundCrossB.mk" => pi(const("IBoundCrossA"), const("IBoundCrossB")) })
    ]
    mismatch_a = family("IBoundMismatchA", pi(n, s1))
    mismatch_b = family("IBoundMismatchB", pi(b, s1))
    index_count_a = family("IBoundIndexCountA", pi(n, s1), {
      "IBoundIndexCountA.mk" => pi(n, app(const("IBoundIndexCountA"), var(0)))
    })
    index_count_b = family("IBoundIndexCountB", pi(n, pi(n, s1)), {
      "IBoundIndexCountB.mk" => pi(n, pi(n, app(const("IBoundIndexCountB"), var(1), var(0))))
    })
    [
      ["unaryParamGood", [unary], { parameters: 1 }],
      ["indexZeroCtor", [index], {}],
      ["indexDependentCtor", [dependent_index], { parameters: 1 }],
      ["twoParamsDependentIndex", [dependent_params], { parameters: 2 }],
      ["missingParameter", [index], { parameters: 1 }],
      ["wrongParameter", [wrong_parameter], { parameters: 1 }],
      ["badConstructorResult", [bad_constructor], {}],
      ["nestedPositive", [nested_positive], {}],
      ["nestedNegative", [nested_negative], {}],
      ["crossMutual", cross_mutual, {}],
      ["negativeOccurrence", [negative], {}],
      ["recursiveOccurrenceInResultIndex", [recursive_index], {}],
      ["fieldUniverseTooLarge", [field_universe_too_large], {}],
      ["propAllowsLargeFieldUniverse", [prop_field_universe], {}],
      ["imaxZeroAllowsLargeFieldUniverse", [imax_zero_field_universe], { levels: [:u] }],
      ["recursiveUniverseMismatch", [recursive_universe_mismatch], { parameters: 1, levels: [:u] }],
      ["mutualSameParameters", [mutual_a, mutual_b], { parameters: 1 }],
      ["mutualParameterMismatch", [mismatch_a, mismatch_b], { parameters: 1 }],
      ["mutualDifferentIndexCounts", [index_count_a, index_count_b], { parameters: 1 }],
      ["mutualUniverseMismatch", [family("IBoundUniverseA", s1), family("IBoundUniverseB", s0)], {}],
      ["universeParamGood", [level_u], { parameters: 1, levels: [:u] }],
      ["universeParamMissing", [level_u], { parameters: 1 }],
      ["universeParamsDifferentResults", [family("IBoundResultU", sort(:u)), family("IBoundResultV", sort(:v))], { levels: %i[u v] }],
      ["mutualEmpty", [], {}],
      ["parameterCountTooLarge", [unary], { parameters: 2 }],
      ["ctorDomainNotType", [family("IBoundBadDomain", s1, { "IBoundBadDomain.mk" => pi(nat(0), const("IBoundBadDomain")) })], {}]
    ]
  end

  def rows
    cases.to_h do |label, families, options|
      environment = MiniLean::Prelude.new
      begin
        environment.add_decl_core(:inductive, families: families, **options)
        [label, true]
      rescue MiniLean::Error
        [label, false]
      end
    end
  end

  def native_rows
    output, status = Open3.capture2e("lean", File.join(__dir__, "InductiveBoundaryParity.lean"))
    raise "official inductive boundary probe failed: #{output}" unless status.success?

    parsed = output.lines.filter_map do |line|
      match = line.match(/^IBOUND (\S+) (true|false)$/)
      [match[1], match[2] == "true"] if match
    end
    raise "expected 26 native boundary rows, got #{parsed.size}" unless parsed.size == 26
    parsed.to_h
  end

  def compare
    official = native_rows
    ruby = rows
    raise "inductive boundary labels differ" unless official.keys.sort == ruby.keys.sort
    official.each do |label, expected|
      actual = ruby.fetch(label)
      raise "inductive boundary mismatch at #{label}: Lean=#{expected} Ruby=#{actual}" unless expected == actual
      puts "IBOUND #{label} #{actual}"
    end
  end
end

InductiveBoundaryParityProbe.compare if $PROGRAM_NAME == __FILE__
