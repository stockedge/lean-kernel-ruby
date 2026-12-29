# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module RegularProbe
  extend MiniLean::Terms
  module_function

  def cases(counts = [16, 256, 512, 1024])
    k = MiniLean::Prelude.new
    n = const("Nat")
    { "passNat" => var(0), "ignoreNat" => nat(0) }.flat_map do |name, body|
      k.definition(name, pi(n, n), lam(n, body), hint: 1)
      fn = const(name)
      counts.flat_map do |count|
        wrap = ->(base) { count.times.reduce(base) { |term, _| app(fn, term) } }
        left = wrap.call(nat(0))
        { same: const("Nat.zero"), different: nat(1) }.map do |label, rhs|
          answer = k.kernel_is_def_eq?(left, wrap.call(rhs))
          "CALL #{name} #{count} #{label} #{answer}"
        end
      end
    end
  end

  def projection_cases(counts = [16, 1024, 2048, 4096])
    k = MiniLean::Prelude.new
    n = const("Nat")
    box = const("ProbeWrap")
    k.inductive({ "ProbeWrap" => [sort(1), { "ProbeWrap.mk" => pi(n, box) }] })
    %w[boxA boxB].each do |name|
      k.definition(name, pi(n, box), lam(n, app(const("ProbeWrap.mk"), var(0))), hint: 1)
    end
    tower = lambda do |name, count, base|
      fn = const(name)
      count.times.reduce(base) { |term, _| proj("ProbeWrap", 0, app(fn, term)) }
    end
    counts.map do |count|
      left = tower.call("boxA", count, nat(0))
      right = tower.call("boxB", count, const("Nat.zero"))
      "PROJ #{count} #{k.kernel_is_def_eq?(left, right)}"
    end
  end

  def eta_cases(counts = [4, 8, 16, 512])
    base = MiniLean::Prelude.new
    n = const("Nat")
    counts.flat_map do |count|
      k = base.dup
      type = count.times.reduce(n) { |body, _| pi(n, body) }
      fn = k.declare("etaFn", type)
      args = count.times.map { |i| var(count - i - 1) }
      expand = ->(xs) { count.times.reduce(app(fn, *xs)) { |body, _| lam(n, body) } }
      expanded = expand.call(args)
      pairs = { left: [expanded, fn], right: [fn, expanded], wrong: [expand.call(args.reverse), fn] }
      rows = pairs.map do |label, (a, b)|
        "ETADEEP #{count} #{label} #{k.kernel_is_def_eq?(a, b)}"
      end

      index = k.declare("etaOn", pi(type, sort(1)))
      witness = k.declare("etaWitness", app(index, fn))
      limits = count == 512 ? [1, 64, 65, 256] : [1, 2, 3, 256]
      limits.each do |depth|
        result = begin
          k.add_decl_core(:definition, name: "etaResult", type: app(index, expanded),
                          value: witness, hint: :opaque, max_rec_depth: depth)
          "ok"
        rescue MiniLean::DepthExceeded
          "depth"
        end
        rows << "ETADEPTH #{count} #{depth} #{result}"
      end
      rows
    end
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "Regular.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^(ETADEEP|ETADEPTH|PROJ|CALL) /).map(&:strip)
    actual = eta_cases + projection_cases + cases
    abort "Lean #{official - actual} Ruby #{actual - official}" unless official == actual
    puts actual
  end
end

RegularProbe.compare if $PROGRAM_NAME == __FILE__
