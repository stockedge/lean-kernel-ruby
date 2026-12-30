# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module LocalContextParityProbe
  module_function

  def entry(variable, type, name: nil, value: nil, nondep: false)
    MiniLean::Context::DiagnosticScope::Entry.new(
      variable: variable, name: name, info: "default", type: type, value: value, nondep: nondep
    )
  end

  def rows
    k = MiniLean::Prelude.new
    nat = ["const", "Nat", []]
    zero = ["nat", 0]
    outer = ["fvar", :outerId]
    inner = ["fvar", :innerId]
    shadowed = k.in_local_context([
      entry(outer, nat, name: "x"), entry(inner, nat, name: "x")
    ])

    anonymous = ["fvar", "_@.internal.1"]
    anonymous_context = k.in_local_context([entry(anonymous, nat)])
    unknown = ["fvar", :notInContext]

    result = {
      "shadowed" => row(shadowed, inner, nat, inner, outer),
      "anonymousInternal" => row(anonymous_context, anonymous, nat, anonymous, anonymous),
      "unknown" => [check_fails?(k, unknown), whnf_is?(k, unknown, unknown), k.kernel_is_def_eq_guarded?(unknown, unknown)]
    }

    { "letDependent" => :dependentLet, "letNondep" => :nondepLet }.each do |label, id|
      variable = ["fvar", id]
      local = k.in_local_context([entry(variable, nat, name: "x", value: zero, nondep: label == "nondepLet")])
      result[label] = row(local, variable, nat, zero, zero)
    end

    type = ["fvar", :typeLocal]
    value = ["fvar", :valueLocal]
    let_value = ["fvar", :letLocal]
    dependent = k.in_local_context([
      entry(type, ["sort", 1], name: "T"),
      entry(value, type, name: "x"),
      entry(let_value, type, name: "y", value: value, nondep: true)
    ])
    result["dependentLet"] = row(dependent, let_value, type, value, value)

    pair_name = "LocalPair"
    pair = ["const", pair_name, []]
    k.inductive({ pair_name => [["sort", 1], { "LocalPair.mk" => k.pi(nat, k.pi(nat, pair)) }] })
    local_pair = ["fvar", :pairLocal]
    pair_context = k.in_local_context([entry(local_pair, pair, name: "p")])
    first = ["proj", pair_name, 0, local_pair]
    result["projectionLocal"] = row(pair_context, first, nat, first, first)

    projection_let = ["fvar", :projectionLet]
    projected_context = k.in_local_context([
      entry(local_pair, pair, name: "p"), entry(projection_let, nat, name: "field", value: first)
    ])
    result["projectionLet"] = row(projected_context, projection_let, nat, first, first)

    invalid = ["proj", pair_name, 2, local_pair]
    result["projectionInvalid"] = [check_fails?(pair_context, invalid), whnf_is?(pair_context, invalid, invalid),
                                    pair_context.kernel_is_def_eq_guarded?(invalid, invalid)]
    result["projectionInvalidVsValid"] = [check_fails?(pair_context, invalid), whnf_is?(pair_context, invalid, invalid),
                                           pair_context.kernel_is_def_eq_guarded?(invalid, first)]
    result
  end

  def row(environment, term, expected_type, expected_whnf, other)
    [check_is?(environment, term, expected_type), whnf_is?(environment, term, expected_whnf),
     environment.kernel_is_def_eq_guarded?(term, other)]
  end

  def check_is?(environment, term, expected)
    environment.kernel_check(term) == expected
  rescue MiniLean::Error
    false
  end

  def check_fails?(environment, term)
    environment.kernel_check(term)
    false
  rescue MiniLean::Error
    true
  end

  def whnf_is?(environment, term, expected)
    environment.kernel_whnf(term) == expected
  rescue MiniLean::Error
    false
  end

  def native_rows
    output, status = Open3.capture2e("lean", File.join(__dir__, "LocalContextParity.lean"))
    raise "official local-context probe failed: #{output}" unless status.success?

    parsed = output.lines.filter_map do |line|
      match = line.match(/^LCTX (\S+) (true|false) (true|false) (true|false)$/)
      [match[1], match.captures.drop(1).map { |flag| flag == "true" }] if match
    end
    raise "expected 10 native local-context rows, got #{parsed.size}" unless parsed.size == 10
    parsed.to_h
  end

  def compare
    official = native_rows
    ruby = rows
    raise "local-context label mismatch: Lean=#{official.keys} Ruby=#{ruby.keys}" unless official.keys.sort == ruby.keys.sort
    official.each do |label, expected|
      observed = ruby.fetch(label)
      raise "local-context mismatch at #{label}: Lean=#{expected} Ruby=#{observed}" unless observed == expected
      puts "LCTX #{label} #{observed.map { |value| value ? 'true' : 'false' }.join(' ')}"
    end
  end
end

LocalContextParityProbe.compare if $PROGRAM_NAME == __FILE__
