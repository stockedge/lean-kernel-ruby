# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module CheckerSurfaceProbe
  module_function

  def result_code
    yield
    1
  rescue MiniLean::Error
    0
  end

  def property_code(kernel, term)
    kernel.kernel_is_prop?(term) ? 1 : 2
  rescue MiniLean::Error
    0
  end

  def sort_code(kernel, term, expected)
    kernel.kernel_ensure_sort(term) == expected ? 1 : 2
  rescue MiniLean::Error
    0
  end

  def ruby_rows
    kernel = MiniLean::Checker.new
    nat = ["const", "Nat", []]
    kernel.declare("Nat", ["sort", 1])
    kernel.declare("Nat.zero", nat)
    kernel.declare("Nat.succ", ["pi", nat, nat])
    kernel.declare("True", ["sort", 0])
    kernel.declare("True.intro", ["const", "True", []])
    universe_term = ["sort", :u]
    bad_app = ["app", ["const", "Nat.succ", []], ["const", "True.intro", []]]
    rows = []
    rows << "SURFACE check-default-unknown-universe #{result_code { kernel.kernel_check(universe_term) }}"
    rows << "SURFACE check-empty-list-unknown-universe #{result_code { kernel.kernel_check_with_level_params(universe_term, []) }}"
    rows << "SURFACE check-matching-list-unknown-universe #{result_code { kernel.kernel_check_with_level_params(universe_term, [:u]) }}"
    rows << "SURFACE check-other-list-unknown-universe #{result_code { kernel.kernel_check_with_level_params(universe_term, [:v]) }}"
    rows << "SURFACE check-default-bad-application #{result_code { kernel.kernel_check(bad_app) }}"
    rows << "SURFACE check-matching-list-bad-application #{result_code { kernel.kernel_check_with_level_params(bad_app, [:u]) }}"

    kernel.declare("imaxProp", ["sort", [:imax, 1, 0]])
    kernel.declare("P", ["sort", 0])
    kernel.declare("P.proof", ["const", "P", []])
    rows << "SURFACE prop-true-type #{property_code(kernel, ["const", "P", []])}"
    rows << "SURFACE prop-true-proof #{property_code(kernel, ["const", "P.proof", []])}"
    rows << "SURFACE prop-nat-type #{property_code(kernel, ["const", "Nat", []])}"
    rows << "SURFACE prop-nat-value #{property_code(kernel, ["const", "Nat.zero", []])}"
    rows << "SURFACE prop-imax-zero #{property_code(kernel, ["const", "imaxProp", []])}"
    rows << "SURFACE prop-bad-application #{property_code(kernel, bad_app)}"

    kernel.declare("sortAlias", ["sort", 1], ["sort", 0], hint: 1)
    rows << "SURFACE sort-literal #{sort_code(kernel, ["sort", 0], ["sort", 0])}"
    rows << "SURFACE sort-reducible-alias #{sort_code(kernel, ["const", "sortAlias", []], ["sort", 0])}"
    rows << "SURFACE sort-non-sort #{sort_code(kernel, ["const", "Nat", []], ["sort", 0])}"
    rows
  end

  def compare!(binary: ENV.fetch("LEAN_CHECKER_SURFACE_NATIVE", File.expand_path("../tmp/checker_surface_native.exe", __dir__)))
    raise "run tools/build_checker_surface_native.ps1 first" unless File.file?(binary)
    output, status = Open3.capture2e(binary)
    raise "native checker surface probe failed: #{output}" unless status.success?
    native = output.lines.grep(/^SURFACE /).map(&:strip)
    ruby = ruby_rows
    raise "Lean type_checker / Ruby mismatch: native #{native.inspect}; Ruby #{ruby.inspect}" unless native == ruby
    puts "公式 C++ check / is_prop / ensure_sort と Ruby が #{native.length} 判定で一致"
    true
  end
end

CheckerSurfaceProbe.compare! if $PROGRAM_NAME == __FILE__
