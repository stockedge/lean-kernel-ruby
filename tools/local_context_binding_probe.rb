# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module LocalContextBindingProbe
  extend MiniLean::Terms
  module_function

  def ruby_rows
    nat = const("Nat")
    zero = nat(0)
    dead_id = :dead
    dead = ["fvar", dead_id]
    body = const("Nat.zero")
    dead_ctx = MiniLean::Context::LocalContext.empty
      .mk_let_decl(dead_id, "dead", nat, zero, nondep: false)

    rows = {}
    rows["lambda-remove-dead"] = dead_ctx.mk_lambda([dead], body, remove_dead_let: true) == body
    kept_let = ["let", nat, zero, body, "dead"]
    rows["lambda-keep-dead"] = dead_ctx.mk_lambda([dead], body, remove_dead_let: false) == kept_let
    rows["forall-remove-dead"] = dead_ctx.mk_pi([dead], body, remove_dead_let: true) == body
    rows["forall-keep-dead"] = dead_ctx.mk_pi([dead], body, remove_dead_let: false) == kept_let
    rows["used-let-kept"] = dead_ctx.mk_lambda([dead], dead, remove_dead_let: true) ==
      ["let", nat, zero, var(0), "dead"]

    nondep_ctx = MiniLean::Context::LocalContext.empty
      .mk_let_decl(dead_id, "dead", nat, zero, nondep: true)
    rows["nondep-generalized-lambda"] = nondep_ctx.mk_lambda(
      [dead], body, remove_dead_let: true, generalize_nondep_let: true
    ) == lam(nat, body, name: "dead")
    rows["nondep-generalized-forall"] = nondep_ctx.mk_pi(
      [dead], body, remove_dead_let: true, generalize_nondep_let: true
    ) == pi(nat, body, name: "dead")

    type_id = :T
    value_id = :x
    type_var = ["fvar", type_id]
    value_var = ["fvar", value_id]
    dependent_ctx = MiniLean::Context::LocalContext.empty
      .mk_local_decl(type_id, "T", sort(1))
      .mk_local_decl(value_id, "x", type_var)
    expected_dependent = lam(sort(1), lam(var(0), var(0), name: "x"), name: "T")
    rows["dependent-binder-types"] = dependent_ctx.mk_lambda([type_var, value_var], value_var) ==
      expected_dependent

    let_id = :y
    let_var = ["fvar", let_id]
    nested_ctx = dependent_ctx.mk_let_decl(let_id, "y", nat, zero, nondep: false)
    rows["dead-let-under-dependent-binder"] = nested_ctx.mk_lambda(
      [type_var, let_var], type_var, remove_dead_let: true
    ) == lam(sort(1), var(0), name: "T")

    anonymous_name = MiniLean::Names::StructuredName.anonymous
    anonymous_id = :anonymous_binder
    anonymous_var = ["fvar", anonymous_id]
    anonymous_ctx = MiniLean::Context::LocalContext.empty
      .mk_local_decl(anonymous_id, anonymous_name, nat, binder_info: :implicit)
    rows["anonymous-implicit-binder"] = anonymous_ctx.mk_lambda([anonymous_var], anonymous_var) ==
      lam(nat, var(0), info: :implicit)

    underscore_name = MiniLean::Names::StructuredName.str(anonymous_name, "_")
    underscore_id = :underscore_binder
    underscore_var = ["fvar", underscore_id]
    underscore_ctx = MiniLean::Context::LocalContext.empty
      .mk_local_decl(underscore_id, underscore_name, nat, binder_info: :implicit)
    rows["literal-underscore-implicit-binder"] = underscore_ctx.mk_lambda([underscore_var], underscore_var) ==
      lam(nat, var(0), name: underscore_name, info: :implicit)

    anonymous_let_ctx = MiniLean::Context::LocalContext.empty
      .mk_let_decl(anonymous_id, anonymous_name, nat, zero, nondep: true)
    rows["nondep-anonymous-let"] = anonymous_let_ctx.mk_lambda([anonymous_var], anonymous_var) ==
      ["let", nat, zero, var(0), anonymous_name, true]

    rows
  end

  def native_rows
    stdout, stderr, status = Open3.capture3("lean", File.join(__dir__, "LocalContextBinding.lean"))
    raise "native local-context binding probe failed: #{stderr}#{stdout}" unless status.success?

    stdout.lines.filter_map do |line|
      match = line.match(/^LCBIND (\S+) (true|false)$/)
      [match[1], match[2] == "true"] if match
    end.to_h
  end

  def compare
    native = native_rows
    ruby = ruby_rows
    raise "local-context binding labels differ: Lean=#{native.keys} Ruby=#{ruby.keys}" unless native.keys.sort == ruby.keys.sort
    native.each do |label, expected|
      actual = ruby.fetch(label)
      raise "local-context binding mismatch at #{label}: Lean=#{expected} Ruby=#{actual}" unless expected == actual
    end
    puts "LocalContext binding parity: #{native.size} Lean rows matched"
  end
end

LocalContextBindingProbe.compare if $PROGRAM_NAME == __FILE__
