# frozen_string_literal: true

require "open3"
require "json"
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
      detail = [error.kind, error.kind == :other ? error.message : error.details[:name]].compact.join(" ")
      "QUOT #{mode} false #{detail}"
    end
  end

  def reduction_cases
    ready = prepare("valid")
    ready.install_quotient(include_sound: false)
    bare = MiniLean::Checker.new
    n = const("Nat")
    z = nat(0)
    x = nat(7)
    f = lam(n, var(0))
    mk = app(const("Quot.mk", 1), n, z)
    q = app(mk, x)
    rows = []
    [["Quot.lift", [1, 1], [n, z, n, f, z]], ["Quot.ind", [1], [n, z, n, f]]].each do |name, levels, args|
      base = app(const(name, *levels), *args)
      cases = {
        normal: app(base, q), partial: base, shortMk: app(base, mk), longMk: app(base, app(q, z)),
        extra: app(base, q, z), levels: app(const(name), *args, q), let: app(base, bind(n, q, var(0)))
      }
      cases.each do |label, term|
        { true => ready, false => bare }.each do |flag, env|
          value = env.kernel_whnf(term)
          answer = if value == term then "stuck"
                   elsif value == x then "seven"
                   elsif value == app(x, z) then "applied"
                   else raise "unexpected reduction: #{value.inspect}"
                   end
          rows << "QRED #{name} #{label} #{flag} #{answer}"
        end
      end
    end
    rows
  end

  def limit_cases
    parent = prepare("valid")
    { budget: nil, cancel: -> { true } }.map do |label, token|
      # 同じスレッドで次の公理を検査し、商型の登録が予算を消費したか調べる。
      Thread.new do
        child = parent.add_decl_core(:quotient, max_heartbeats: 1, max_rec_depth: 1, cancelled: token)
        after = child.add_decl_core(:axiom, name: "AfterQuot", type: sort(0), max_heartbeats: 1, max_rec_depth: 1)
        "QLIMIT #{label} ok #{after.contains_constant?('AfterQuot')}"
      rescue MiniLean::HeartbeatExceeded
        "QLIMIT #{label} timeout"
      rescue MiniLean::Interrupted
        "QLIMIT #{label} interrupt"
      end.value
    end
  end

  def compare_environments(out)
    parent = prepare("valid")
    child = parent.extend_environment { |k| k.install_quotient(include_sound: false) }
    rows = out.lines.grep(/^QENV /)
    abort "missing quotient environments" unless rows.map { |line| line.split[1] } == %w[parent child]
    rows.zip([parent, child]).each do |line, checker|
      _, label, initialized, names = line.split(" ", 4)
      abort "wrong quotient flag: #{label}" unless initialized == checker.quotient_initialized?.to_s
      actual = checker.each_constant.map { |_, info| info.name }
      abort "wrong constants: #{label}" unless JSON.parse(names).sort == actual.sort
      puts line
    end
  end

  def compare
    out, status = Open3.capture2e("lean", "tools/Quotient.lean")
    abort out unless status.success?
    compare_environments(out)
    limits = out.lines.grep(/^QLIMIT /).map(&:strip)
    actual = limit_cases
    abort "Lean #{limits} Ruby #{actual}" unless limits == actual
    puts limits
    rows = out.lines.grep(/^QUOT /)
    modes = %w[missing axiom empty two extra mono type beta valid repeat Quot Quot.mk Quot.lift Quot.ind Quot.sound]
    abort "missing quotient probes" unless rows.map { |line| line.split[1] } == modes
    rows.each do |line|
      actual = report(line.split[1])
      abort "#{line.strip} Ruby #{actual}" unless actual == line.strip
      puts line
    end
    reductions = out.lines.grep(/^QRED /).map(&:strip)
    actual = reduction_cases
    abort "Lean only #{reductions - actual}, Ruby only #{actual - reductions}" unless reductions == actual
    puts reductions
  end
end

QuotientProbe.compare if $PROGRAM_NAME == __FILE__
