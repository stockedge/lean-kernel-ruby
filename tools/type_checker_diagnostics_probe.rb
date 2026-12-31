# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module TypeCheckerDiagnosticsProbe
  extend MiniLean::Terms
  module_function

  def cases
    k = MiniLean::Prelude.new
    zero = nat(0)
    missing = const("Absent")
    non_function = app(zero, missing)
    bad_argument = app(const("Nat.succ"), missing)
    bad_pi = pi(zero, missing)
    bad_lambda = lam(zero, missing)
    bad_projection_subject = proj("Absent", 2**80, missing)
    bad_projection_shape = proj("Nat", 2, const("Nat.zero"))

    {
      "function-before-bad-argument" => captures?(k, non_function, :funExpected) do |args|
        args.last == non_function
      end,
      "argument-after-good-function" => captures?(k, bad_argument, :unknownConstant) do |args|
        args.last == "Absent"
      end,
      "pi-domain-before-body" => captures?(k, bad_pi, :typeExpected) do |args|
        args.last == zero
      end,
      "lambda-domain-before-body" => captures?(k, bad_lambda, :typeExpected) do |args|
        args.last == zero
      end,
      "projection-subject-before-index" => captures?(k, bad_projection_subject, :unknownConstant) do |args|
        args.last == "Absent"
      end,
      "projection-shape" => captures?(k, bad_projection_shape, :invalidProj) do |args|
        args.last == bad_projection_shape
      end
    }
  end

  def captures?(checker, term, kind)
    checker.kernel_check(term)
    false
  rescue MiniLean::Error => error
    error.kind == kind && yield(error.kernel_arguments)
  end

  def native_rows
    output, status = Open3.capture2e("lean", File.join(__dir__, "TypeCheckerDiagnostics.lean"))
    raise "Lean type checker diagnostic probe failed: #{output}" unless status.success?

    output.lines.filter_map do |line|
      match = line.match(/^CHECKDIAG (\S+) (true|false)$/)
      [match[1], match[2] == "true"] if match
    end.to_h
  end

  def compare
    native = native_rows
    ruby = cases
    raise "type checker diagnostic labels differ" unless native.keys.sort == ruby.keys.sort

    native.each do |label, expected|
      actual = ruby.fetch(label)
      raise "diagnostic mismatch #{label}: Lean=#{expected}, Ruby=#{actual}" unless expected == actual
    end
    native
  end
end

if $PROGRAM_NAME == __FILE__
  TypeCheckerDiagnosticsProbe.compare.each do |label, matched|
    puts "CHECKDIAG #{label} #{matched}"
  end
end
