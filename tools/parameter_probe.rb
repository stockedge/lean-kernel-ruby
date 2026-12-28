# frozen_string_literal: true

require_relative "../lib/prelude"

module ParameterProbe
  extend MiniLean::Terms
  module_function

  def accepts?(wrap_domain, wrap_argument)
    checker = MiniLean::Prelude.new
    family = forall(sort(1)) { |a| pi(a, sort(1)) }
    ctor = forall(sort(1)) do |a|
      domain = wrap_domain ? app(lam(sort(1), var(0)), a) : a
      forall(domain) do |x|
        argument = wrap_argument ? app(lam(a, var(0)), x) : x
        app(const("ProbeFamily"), a, argument)
      end
    end
    checker.inductive({ "ProbeFamily" => [family, { "ProbeFamily.mk" => ctor }] }, parameters: 2)
    true
  rescue MiniLean::Error => e
    raise unless e.message == "nonuniform parameters" || e.message == "parameter mismatch"
    false
  end

  def mutual?(different)
    first = forall(sort(1)) { |a| pi(a, sort(1)) }
    second = forall(sort(1)) do |a|
      domain = different ? const("Nat") : app(lam(sort(1), var(0)), a)
      pi(domain, sort(1))
    end
    families = { "ProbeLeft" => [first, {}], "ProbeRight" => [second, {}] }
    MiniLean::Prelude.new.inductive(families, parameters: 2)
    true
  rescue MiniLean::Error => e
    raise unless e.message == "parameter mismatch"
    false
  end

  def compare
    require "open3"
    out, status = Open3.capture2e("lean", File.join(__dir__, "Parameters.lean"))
    abort out unless status.success?
    results = out.lines.grep(/^PARAM /).map(&:strip)
    expected = [false, true].product([false, true]).map do |domain, argument|
      "PARAM #{domain} #{argument} #{accepts?(domain, argument)}"
    end
    [false, true].each { |d| expected << "PARAM mutual #{d} #{mutual?(d)}" }
    abort "Lean: #{results.inspect}\nRuby: #{expected.inspect}" unless results.sort == expected.sort
    puts results
  end
end

ParameterProbe.compare if $PROGRAM_NAME == __FILE__
