# frozen_string_literal: true

require "json"
require "open3"
require_relative "../lib/prelude"

module TypeCheckerInferParityProbe
  module_function

  def compare(binary: ENV.fetch("LEAN_INFER_NATIVE", File.expand_path("../tmp/type_checker_infer_native.exe", __dir__)))
    native_out, status = Open3.capture2(binary)
    raise "公式 C++ infer probe が失敗しました (#{status.exitstatus}): #{native_out}" unless status.success?

    native = JSON.parse(native_out)
    ruby = ruby_results
    raise "native binder name mismatch control must return code 2" unless native[11] == 2
    raise "native binder info mismatch control must return code 2" unless native[12] == 2
    raise "Ruby binder name mismatch control must return code 2" unless ruby[11] == 2
    raise "Ruby binder info mismatch control must return code 2" unless ruby[12] == 2
    unless native == ruby
      labels = %w[bad_application bad_lambda bad_pi bad_let_value bad_let_type metadata orphan_universe
                  loose_bvar loose_lambda loose_let dependent_let binder_name_mismatch binder_info_mismatch]
      differences = labels.each_index.filter_map { |i| "#{labels[i]}: native=#{native[i]} ruby=#{ruby[i]}" unless native[i] == ruby[i] }
      raise "公式 C++ infer と Ruby の不一致:\n#{differences.join("\n")}"
    end
    puts "公式 C++ type_checker::infer と Ruby の13ケースが一致: #{native.inspect}"
    true
  end

  def ruby_results
    k = MiniLean::Prelude.new
    t = Object.new.extend(MiniLean::Terms)
    domain = t.nat(0)
    bad_lambda = t.lam(domain, t.var(0), name: "x", info: :strictImplicit)
    expected_lambda = t.pi(domain, domain, name: "x", info: :strictImplicit)
    cases = [
      [t.app(t.const("Nat.succ"), t.const("True.intro")), t.const("Nat")],
      [bad_lambda, expected_lambda],
      [t.pi(domain, t.const("Nat"), name: "x"), t.sort(0)],
      [t.bind(t.const("Nat"), t.const("True.intro"), t.const("Nat.zero"), name: "z", nondep: true), t.const("Nat")],
      [t.bind(t.const("Nat.zero"), t.const("Nat.zero"), t.const("Nat.zero"), name: "z", nondep: true), t.const("Nat")],
      [["mdata", {}, t.const("Nat.zero")], t.const("Nat")],
      [t.sort(:unlisted), t.sort([:succ, :unlisted])],
      [t.var(0), t.const("Nat")],
      [t.lam(t.var(0), t.var(0), name: "x"), t.sort(0)],
      [t.bind(t.const("Nat"), t.var(0), t.const("Nat.zero"), name: "z"), t.const("Nat")],
      [t.bind(t.sort(1), t.const("Nat"), t.lam(t.var(0), t.var(0), name: "arg", info: :implicit), name: "A"),
       t.bind(t.sort(1), t.const("Nat"), t.pi(t.var(0), t.var(1), name: "arg", info: :implicit), name: "A")],
      [bad_lambda, t.pi(domain, domain, name: "other", info: :strictImplicit)],
      [bad_lambda, t.pi(domain, domain, name: "x", info: :default)]
    ]
    cases.map do |term, expected|
      begin
        k.kernel_infer_type(term) == expected ? 1 : 2
      rescue MiniLean::Error
        0
      end
    end
  end
end

TypeCheckerInferParityProbe.compare if $PROGRAM_NAME == __FILE__
