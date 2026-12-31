# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module KernelReductionApiProbe
  extend MiniLean::Terms
  module_function

  def result_code(actual, expected)
    actual == expected ? 1 : 2
  rescue MiniLean::Error
    0
  end

  def unfold_code(checker, term, expected)
    actual = checker.unfold_definition(term)
    if expected.nil?
      actual.nil? ? 1 : 2
    else
      actual == expected ? 1 : 2
    end
  rescue MiniLean::Error
    0
  end

  def ruby_rows
    checker = MiniLean::Checker.new(lean_nat: false)
    checker.polymorphic("Nat", [], sort(1))
    nat_type = const("Nat")
    checker.polymorphic("Nat.zero", [], nat_type)
    zero = nat(0)
    one = nat(1)
    checker.polymorphic("Nat.succ", [], pi(nat_type, nat_type))
    five = app(const("Nat.succ"), app(const("Nat.succ"), app(const("Nat.succ"), app(const("Nat.succ"), app(const("Nat.succ"), const("Nat.zero"))))))
    checker.definition("apiNatAlias", nat_type, const("Nat.zero"))
    checker.inductive({ "ApiBit" => [sort(1), { "ApiBit.off" => const("ApiBit"), "ApiBit.on" => const("ApiBit") }] })
    checker.definition("apiOnAlias", const("ApiBit"), const("ApiBit.on"))
    checker.inductive({ "ApiBox" => [sort(1), { "ApiBox.mk" => pi(nat_type, const("ApiBox")) }] })
    checker.definition("apiBoxAlias", const("ApiBox"), app(const("ApiBox.mk"), five))
    checker.definition("apiBoxAlias2", const("ApiBox"), app(const("ApiBox.mk"), five))
    checker.inductive({ "ApiPair" => [sort(1), {
      "ApiPair.mk" => pi(nat_type, pi(nat_type, const("ApiPair")))
    }] })
    checker.definition("apiPairAlias", const("ApiPair"),
                       app(const("ApiPair.mk"), const("Nat.zero"),
                           app(const("Nat.succ"), const("Nat.zero"))))
    checker.definition("apiIdNat", pi(nat_type, nat_type), lam(nat_type, var(0)))
    checker.polymorphic("apiUniverseSort", [:u], sort([:succ, :u]), sort(:u))

    alias_const = const("apiNatAlias")
    id_call = app(const("apiIdNat"), five)
    id_body = lam(nat_type, var(0))
    rows = []
    rows << "REDAPI core-alias-stuck #{result_code(checker.kernel_whnf_core(alias_const), alias_const)}"
    rows << "REDAPI core-id-call-stuck #{result_code(checker.kernel_whnf_core(id_call), id_call)}"

    motive = lam(const("ApiBit"), nat_type)
    rec_call = app(const("ApiBit.rec", 1), motive, zero, one, const("apiOnAlias"))
    rows << "REDAPI core-rec-normal #{result_code(checker.kernel_whnf_core(rec_call), one)}"
    rows << "REDAPI core-rec-cheap-rec #{result_code(checker.kernel_whnf_core(rec_call, cheap_rec: true), rec_call)}"
    rows << "REDAPI core-rec-cheap-proj #{result_code(checker.kernel_whnf_core(rec_call, cheap_proj: true), one)}"
    rows << "REDAPI core-rec-both-cheap #{result_code(checker.kernel_whnf_core(rec_call, cheap_rec: true, cheap_proj: true), rec_call)}"

    projection = proj("ApiBox", 0, const("apiBoxAlias"))
    literal_five = app(const("OfNat.ofNat", 1), const("Nat"), nat(5), app(const("instOfNatNat"), nat(5)))
    literal_projection = proj("ApiBox", 0, app(const("ApiBox.mk"), literal_five))
    rows << "REDAPI core-proj-literal-field #{result_code(checker.kernel_whnf_core(literal_projection), literal_five)}"
    rows << "REDAPI core-proj-normal #{result_code(checker.kernel_whnf_core(projection), five)}"
    rows << "REDAPI core-proj-cheap-rec #{result_code(checker.kernel_whnf_core(projection, cheap_rec: true), five)}"
    rows << "REDAPI core-proj-cheap-proj #{result_code(checker.kernel_whnf_core(projection, cheap_proj: true), projection)}"
    rows << "REDAPI core-proj-both-cheap #{result_code(checker.kernel_whnf_core(projection, cheap_rec: true, cheap_proj: true), projection)}"

    projection2 = proj("ApiBox", 0, const("apiBoxAlias2"))
    pair_projection = proj("ApiPair", 0, const("apiPairAlias"))
    pair_right_projection = proj("ApiPair", 1, const("apiPairAlias"))
    defeq = lambda do |label, left, right|
      rows << "DEFEQAPI #{label} #{checker.kernel_is_def_eq?(left, right) ? 1 : 2}"
    end
    defeq.call("projection-alias-field", projection, five)
    defeq.call("projection-alias-constructor", projection,
               proj("ApiBox", 0, app(const("ApiBox.mk"), five)))
    defeq.call("projection-two-aliases", projection, projection2)
    defeq.call("projection-alias-wrong-field", projection, app(const("Nat.succ"), five))
    defeq.call("projection-pair-first", pair_projection, const("Nat.zero"))
    defeq.call("projection-pair-second", pair_right_projection, app(const("Nat.succ"), const("Nat.zero")))
    defeq.call("projection-pair-distinct", pair_projection, pair_right_projection)

    rows << "REDAPI unfold-definition #{unfold_code(checker, alias_const, const("Nat.zero"))}"
    rows << "REDAPI unfold-application #{unfold_code(checker, id_call, app(id_body, five))}"
    rows << "REDAPI unfold-no-value #{unfold_code(checker, const("Nat"), nil)}"
    rows << "REDAPI unfold-unknown #{unfold_code(checker, const("notImported"), nil)}"
    rows << "REDAPI unfold-missing-level #{unfold_code(checker, const("apiUniverseSort"), nil)}"
    rows << "REDAPI unfold-one-level #{unfold_code(checker, const("apiUniverseSort", 0), sort(0))}"
    rows
  end

  def native_rows(binary)
    prefix, prefix_status = Open3.capture2("lean", "--print-prefix")
    raise "cannot locate Lean toolchain" unless prefix_status.success?
    search_path = [File.join(prefix.strip, "lib", "lean"), File.expand_path("../tmp", __dir__)].join(File::PATH_SEPARATOR)
    output, status = Open3.capture2e({ "LEAN_PATH" => search_path }, binary)
    raise "native kernel reduction probe failed: #{output}" unless status.success?

    rows = output.lines.grep(/^REDAPI /).map(&:strip)
    raise "native probe output is incomplete: #{output}" unless rows.size == 17
    raise "native type_checker did not match the expected result: #{output}" unless rows.all? { |row| row.end_with?(" 1") }
    rows
  end

  def native_defeq_rows(binary)
    prefix = File.join(ENV.fetch("LEAN_PREFIX", ""), "lib", "lean")
    if prefix == File.join("", "lib", "lean")
      output, status = Open3.capture2("lean", "--print-prefix")
      raise "cannot locate Lean toolchain" unless status.success?
      prefix = File.join(output.strip, "lib", "lean")
    end
    search_path = [prefix, File.expand_path("../tmp", __dir__)].join(File::PATH_SEPARATOR)
    output, status = Open3.capture2e({ "LEAN_PATH" => search_path }, binary)
    raise "native kernel reduction probe failed: #{output}" unless status.success?
    rows = output.lines.grep(/^DEFEQAPI /).map(&:strip)
    raise "native defeq probe output is incomplete: #{output}" unless rows.size == 7
    raise "native defeq probe had an exception: #{output}" unless rows.none? { |row| row.end_with?(" 0") }
    rows
  end

  def compare!(binary: ENV.fetch("LEAN_KERNEL_REDUCTION_NATIVE", File.expand_path("../tmp/kernel_reduction_native.exe", __dir__)))
    raise "build tools/build_kernel_reduction_native.ps1 first" unless File.file?(binary)

    official = native_rows(binary)
    ruby = ruby_rows
    ruby_reduction = ruby.grep(/^REDAPI /)
    raise "Lean type_checker / Ruby reduction mismatch: native=#{official.inspect} Ruby=#{ruby_reduction.inspect}" unless official == ruby_reduction

    official_defeq = native_defeq_rows(binary)
    ruby_defeq = ruby.grep(/^DEFEQAPI /)
    raise "Lean type_checker / Ruby defeq mismatch: native=#{official_defeq.inspect} Ruby=#{ruby_defeq.inspect}" unless official_defeq == ruby_defeq

    puts "Lean 4.37.1 type_checker WHNF core / unfold matched Ruby in #{official.length} cases; lazy-delta projection defeq matched in #{official_defeq.length} cases"
    true
  end
end

KernelReductionApiProbe.compare! if $PROGRAM_NAME == __FILE__
