# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module QuotientProbe
  extend MiniLean::Terms
  module_function

  def prepare(mode)
    k = MiniLean::Checker.new
    return k if mode == "missing"

    levels = mode == "mono" ? [] : [:w]
    domain = sort(levels.first || 1)
    output = sort(mode == "type" ? 1 : 0)
    family = pi(domain, pi(var(0), pi(var(1), output)))
    if mode == "axiom"
      k.polymorphic("Eq", [:w], family)
      return k
    end

    index = mode == "beta" ? app(lam(var(1), var(0)), var(0)) : var(0)
    result = app(const("Eq", *levels), var(1), var(0), index)
    result = pi(sort(0), shift(result, 1)) if mode == "extra"
    refl = pi(domain, pi(var(0), result))
    names = case mode
            when "empty" then []
            when "two" then %w[Eq.first Eq.second]
            else ["Eq.otherName"]
            end
    k.inductive({ "Eq" => [family, names.to_h { |name| [name, refl] }] }, parameters: 2, levels: levels)
    k.declare(mode, sort(0)) if mode.start_with?("Quot")
    k.install_quotient(include_sound: false) if mode == "repeat"
    k
  end

  def accepted?(checker)
    checker.install_quotient(include_sound: false)
    true
  rescue MiniLean::Error
    false
  end

  def report(mode)
    checker = prepare(mode)
    begin
      checker.install_quotient(include_sound: false)
      "QUOT #{mode} true ok"
    rescue MiniLean::Error => error
      detail = [error.kind, error.details[:name]].compact.join(" ")
      "QUOT #{mode} false #{detail}"
    end
  end

  def compare
    out, status = Open3.capture2e("lean", "tools/Quotient.lean")
    abort out unless status.success?
    rows = out.lines.grep(/^QUOT /)
    modes = %w[missing axiom empty two extra mono type beta valid repeat Quot Quot.mk Quot.lift Quot.ind Quot.sound]
    abort "missing quotient probes" unless rows.map { |line| line.split[1] } == modes
    rows.each do |line|
      actual = report(line.split[1])
      abort "#{line.strip} Ruby #{actual}" unless actual == line.strip
      puts line
    end
  end
end
