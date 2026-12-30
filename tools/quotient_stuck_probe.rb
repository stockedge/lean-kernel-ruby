# frozen_string_literal: true

require "open3"
require_relative "quotient_probe"
require_relative "inductive_stuck_probe"

module QuotientStuckProbe
  extend MiniLean::Terms
  module_function

  def run_native
    exe = File.expand_path("../tmp/quotient_stuck_native.exe", __dir__)
    raise "native probe is missing; run build_quotient_stuck_native.ps1" unless File.file?(exe)

    output, status = Open3.capture2e(exe)
    raise "native probe failed (#{status.exitstatus}): #{output}" unless status.success?
    output.lines.map(&:strip).grep(/\A(?:STUCK [QI]|QWHNF|IWHNF|IMAJOR I) /)
  end

  def ruby_stuck_rows
    ready = QuotientProbe.prepare("valid")
    ready.install_quotient(include_sound: false)
    bare = MiniLean::Checker.new
    n = const("Nat")
    z = const("Nat.zero")
    relation = lam(n, lam(n, const("True")))
    quotient_ty = app(const("Quot", 1), n, relation)
    f = lam(n, var(0))
    mk = app(const("Quot.mk", 1), n, relation, z)
    ready = ready.add_decl_without_checking(:definition, name: "QuotStuckAlias", type: quotient_ty, value: mk, hint: 1)
    lift = app(const("Quot.lift", 1, 1), n, relation, n, f, z)
    ind = app(const("Quot.ind", 1), n, relation, f, f)
    alias_term = const("QuotStuckAlias")
    cases = [
      ["lift", ready, app(lift, mk), mk],
      ["lift-extra", ready, app(lift, mk, z), mk],
      ["lift-let", ready, app(lift, bind(n, mk, var(0))), mk],
      ["lift-mdata", ready, app(lift, ["mdata", [], mk]), mk],
      ["lift-alias", ready, app(lift, alias_term), mk],
      ["ind", ready, app(ind, mk), mk],
      ["ind-extra", ready, app(ind, mk, z), mk],
      ["ind-let", ready, app(ind, bind(n, mk, var(0))), mk],
      ["ind-mdata", ready, app(ind, ["mdata", [], mk]), mk],
      ["missing", ready, lift, mk],
      ["callback-nil", ready, app(lift, mk), z],
      ["uninitialized", bare, app(lift, mk), mk],
      ["non-rec", ready, app(const("Nat.succ"), z), mk]
    ]

    cases.map do |label, checker, term, expected_major|
      whnf_calls = 0
      callback_calls = 0
      sentinel = const("Probe.sentinel")
      result = checker.quot_is_stuck(
        term,
        whnf: ->(major) { whnf_calls += 1; checker.whnf(major) },
        is_stuck: ->(major) { callback_calls += 1; major == expected_major ? sentinel : nil }
      )
      state = result == sentinel ? 2 : (result.nil? ? 0 : 3)
      "STUCK Q #{label} #{callback_calls * 100 + whnf_calls * 10 + state}"
    end
  end

  def ruby_whnf_rows
    ready = QuotientProbe.prepare("valid")
    ready.install_quotient(include_sound: false)
    n = const("Nat")
    z = const("Nat.zero")
    relation = lam(n, lam(n, const("True")))
    f = lam(n, var(0))
    mk = app(const("Quot.mk", 1), n, relation, z)
    quotient_ty = app(const("Quot", 1), n, relation)
    ready = ready.add_decl_without_checking(:definition, name: "QuotStuckAlias", type: quotient_ty, value: mk, hint: 1)
    lift = app(const("Quot.lift", 1, 1), n, relation, n, f, z)
    ind = app(const("Quot.ind", 1), n, relation, f, f)
    cases = [
      ["lift", app(lift, mk), z],
      ["lift-extra", app(lift, mk, z), app(z, z)],
      ["lift-missing", lift, lift],
      ["mk-under", app(const("Quot.mk", 1), n), app(const("Quot.mk", 1), n)],
      ["mk-over", app(mk, z), app(mk, z)],
      ["ind", app(ind, mk), z],
      ["ind-extra", app(ind, mk, z), app(z, z)],
      ["ind-mdata", app(ind, ["mdata", [], mk]), z],
      ["lift-let", app(lift, bind(quotient_ty, mk, var(0))), z],
      ["lift-alias", app(lift, const("QuotStuckAlias")), z],
      ["lift-mk-under", app(lift, app(const("Quot.mk", 1), n, relation)), app(lift, app(const("Quot.mk", 1), n, relation))],
      ["lift-mk-over", app(lift, app(mk, z)), app(lift, app(mk, z))]
    ]
    cases.map do |label, term, expected|
      actual = ready.kernel_whnf(term)
      raise "Ruby whnf mismatch for #{label}: #{actual.inspect}" unless actual == expected
      "QWHNF #{label} 1"
    end + [["uninitialized", app(lift, mk), app(lift, mk)]].map do |label, term, expected|
      actual = MiniLean::Checker.new.kernel_whnf(term)
      raise "Ruby uninitialized whnf mismatch" unless actual == expected
      "QWHNF #{label} 1"
    end
  end

  def run
    native = run_native
    expected_native = [
      "STUCK Q lift 112", "STUCK Q lift-extra 112", "STUCK Q lift-let 112",
      "STUCK Q lift-mdata 112", "STUCK Q lift-alias 112", "STUCK Q ind 112",
      "STUCK Q ind-extra 112", "STUCK Q ind-let 112", "STUCK Q ind-mdata 112",
      "STUCK Q missing 0", "STUCK Q callback-nil 110", "STUCK Q uninitialized 112",
      "STUCK Q non-rec 0",
      "STUCK I ctor 112", "STUCK I alias 112", "STUCK I extra 112",
      "STUCK I missing 0", "STUCK I nonrec 0", "STUCK I local 112", "STUCK I k 10",
      "QWHNF lift 1", "QWHNF lift-extra 1", "QWHNF lift-missing 1",
      "QWHNF mk-under 1", "QWHNF mk-over 1", "QWHNF ind 1", "QWHNF ind-extra 1",
      "QWHNF ind-mdata 1", "QWHNF lift-let 1", "QWHNF lift-alias 1", "QWHNF uninitialized 1",
      "QWHNF lift-mk-under 1", "QWHNF lift-mk-over 1",
      "IMAJOR I alias_literal 112", "IMAJOR I alias_constructor 110", "IMAJOR I shape 1"
    ]
    raise "native rows mismatch\nexpected: #{expected_native.join("\n")}\nactual: #{native.join("\n")}" unless native.sort == expected_native.sort

    ruby = ruby_stuck_rows + ruby_whnf_rows + InductiveStuckProbe.rows.reject { |row| row.start_with?("IWHNF ") }
    ruby_expected = expected_native
    raise "Ruby rows mismatch\nexpected: #{ruby_expected.join("\n")}\nactual: #{ruby.join("\n")}" unless ruby.sort == ruby_expected.sort
    (native + ruby).each { |row| puts row }
  end
end

QuotientStuckProbe.run if $PROGRAM_NAME == __FILE__
