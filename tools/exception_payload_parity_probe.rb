# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ExceptionPayloadParityProbe
  extend MiniLean::Terms
  module_function

  def nested_app
    k = MiniLean::Prelude.new
    n = const("Nat")
    body = bind(var(1), var(0), app(const("Nat.succ"), var(0)), name: "y")
    term = lam(sort(1), lam(var(0), body, name: "x"), name: "T", info: :implicit)
    k.kernel_check(term)
    false
  rescue MiniLean::Error => error
    return false unless error.kind == :appTypeMismatch

    env, entries, application, fn_type, actual = error.kernel_arguments
    t, x, y = entries
    entries.map(&:name) == %w[T x y] && t.info == "implicit" && t.type == sort(1) &&
      x.type == t.variable && y.type == t.variable && y.value == x.variable &&
      application == app(const("Nat.succ"), y.variable) && fn_type == pi(n, n, name: "n") &&
      actual == t.variable && env.contains_constant?("Nat") && env.find_constant("t").nil?
  end

  def nested_let_mismatch
    k = MiniLean::Prelude.new
    n = const("Nat")
    term = lam(sort(1), lam(n, bind(n, sort(0), var(0), name: "y"), name: "x", info: :strictImplicit),
               name: "T", info: :implicit)
    k.kernel_check(term)
    false
  rescue MiniLean::Error => error
    return false unless error.kind == :letTypeMismatch

    env, entries, name, given, expected = error.kernel_arguments
    t, x = entries
    entries.map(&:name) == %w[T x] && t.info == "implicit" && x.info == "strictImplicit" &&
      t.type == sort(1) && x.type == n && name == "y" && given == sort(1) && expected == n &&
      env.contains_constant?("Nat")
  end

  def nested_fun_expected
    k = MiniLean::Prelude.new
    n = const("Nat")
    term = lam(sort(1), lam(n, app(var(0), nat(0)), name: "x"), name: "T", info: :implicit)
    k.kernel_check(term)
    false
  rescue MiniLean::Error => error
    return false unless error.kind == :funExpected

    env, entries, application = error.kernel_arguments
    t, x = entries
    entries.map(&:name) == %w[T x] && t.type == sort(1) && x.type == n &&
      application == app(x.variable, nat(0)) && env.contains_constant?("Nat")
  end

  def nested_type_expected
    k = MiniLean::Prelude.new
    term = lam(sort(1), lam(const("Nat"), pi(nat(0), const("Nat")), name: "x"),
               name: "T", info: :implicit)
    k.kernel_check(term)
    false
  rescue MiniLean::Error => error
    return false unless error.kind == :typeExpected

    env, entries, expression = error.kernel_arguments
    entries.map(&:name) == %w[T x] && expression == nat(0) && env.contains_constant?("Nat")
  end

  def nested_invalid_projection
    k = MiniLean::Prelude.new
    n = const("Nat")
    pair = const("PayloadPair")
    k.inductive({ "PayloadPair" => [sort(1), { "PayloadPair.mk" => pi(n, pi(n, pair)) }] })
    term = lam(pair, proj("PayloadPair", 2, var(0)), name: "p", info: :implicit)
    k.kernel_check(term)
    false
  rescue MiniLean::Error => error
    return false unless error.kind == :invalidProj

    env, entries, projection = error.kernel_arguments
    p = entries.fetch(0)
    entries.map(&:name) == ["p"] && p.info == "implicit" && p.type == pair &&
      projection == proj("PayloadPair", 2, p.variable) && env.contains_constant?("PayloadPair")
  end

  def rows
    {
      "nestedApp" => nested_app,
      "nestedLetMismatch" => nested_let_mismatch,
      "nestedFunExpected" => nested_fun_expected,
      "nestedTypeExpected" => nested_type_expected,
      "nestedInvalidProjection" => nested_invalid_projection
    }
  end

  def native_rows
    output, status = Open3.capture2e("lean", File.join(__dir__, "ExceptionPayloadParity.lean"))
    raise "official exception payload probe failed: #{output}" unless status.success?

    parsed = output.lines.filter_map do |line|
      match = line.match(/^PAYLOAD (\S+) (true|false)$/)
      [match[1], match[2] == "true"] if match
    end
    raise "expected five native payload rows, got #{parsed.size}" unless parsed.size == 5
    parsed.to_h
  end

  def compare
    official = native_rows
    ruby = rows
    raise "exception payload labels differ" unless official.keys.sort == ruby.keys.sort
    official.each do |label, expected|
      observed = ruby.fetch(label)
      raise "exception payload mismatch at #{label}: Lean=#{expected} Ruby=#{observed}" unless observed == expected
      puts "PAYLOAD #{label} #{observed}"
    end
  end
end

ExceptionPayloadParityProbe.compare if $PROGRAM_NAME == __FILE__
