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

  def tag_cases(counts = [8, 700, 1024])
    k = MiniLean::Prelude.new
    type = const("Nat")
    a = nat(0)
    other = nat(1)
    b = const("Nat.zero")
    rows = []
    1.upto(counts.max) do |i|
      name = "Tag#{i}"
      family = const(name)
      ctor = "#{name}.mk"
      intro = pi(type, app(family, var(0)))
      k.inductive({ name => [pi(type, sort(1)), { ctor => intro }] }, parameters: 1)
      a = app(const(ctor), a)
      other = app(const(ctor), other) if i <= 8
      type = app(family, b)
      b = k.declare("witness#{i}", type)
      next unless counts.include?(i)

      actual = k.kernel_check(a)
      { type: [type, actual], forward: [b, a], reverse: [a, b] }.each do |label, (lhs, rhs)|
        rows << "TAGCHAIN #{i} #{label} #{k.kernel_is_def_eq?(lhs, rhs)}"
      end
      rows << "TAGCHAIN #{i} different #{k.kernel_is_def_eq?(b, other)}" if i == 8
    end
    rows
  end

  def proof_cases(counts = [8, 16, 512, 1024])
    k = MiniLean::Prelude.new
    proposition = k.declare("ChainP", sort(0))
    left = k.declare("chainA", proposition)
    right = k.declare("chainB", proposition)
    rows = []
    1.upto(counts.max) do |i|
      predicate = k.declare("chainQ.#{i}", pi(proposition, sort(0)))
      lift = k.declare("chainLift.#{i}", pi(proposition, app(predicate, var(0))))
      proposition = app(predicate, left)
      left = k.declare("chainProof.#{i}", proposition)
      right = app(lift, right)
      next unless counts.include?(i)

      actual = k.kernel_check(right)
      { type: [proposition, actual], forward: [left, right], reverse: [right, left] }.each do |label, (a, b)|
        rows << "PROOFCHAIN #{i} #{label} #{k.kernel_is_def_eq?(a, b)}"
      end
      lower = i / 16
      { same: proposition, other: const("ChainP") }.each do |label, expected|
        [lower, lower + 1].each do |depth|
          result = proof_registration(k, expected, right, depth)
          rows << "PROOFCHAIN #{i} #{label} #{depth} #{result}"
        end
      end
    end
    rows
  end

  def proof_registration(k, type, proof, depth)
    k.add_decl_core(:theorem, name: "proofResult", type: type, value: proof, max_rec_depth: depth)
    "ok"
  rescue MiniLean::DepthExceeded
    "depth"
  rescue MiniLean::Error => error
    raise unless error.kind == :declTypeMismatch
    "mismatch"
  end

  def alternating_cases(counts = [8, 16, 512, 1024])
    base = MiniLean::Prelude.new
    n = const("Nat")
    observe = base.declare("observeLambda", pi(pi(n, n), n))
    index = base.declare("observeIndex", pi(n, sort(1)))
    counts.flat_map do |count|
      k = base.dup
      wrap = ->(leaf) { count.times.reduce(leaf) { |term, _| app(observe, lam(n, term)) } }
      left = wrap.call(nat(0))
      right = wrap.call(const("Nat.zero"))
      rows = { same: right, different: wrap.call(nat(1)) }.map do |label, other|
        "ALTAPP #{count} #{label} #{k.kernel_is_def_eq?(left, other)}"
      end
      witness = k.declare("observeWitness", app(index, right))
      lower = count / 8
      [lower, lower + 1].each do |depth|
        result = registration(k, app(index, left), witness, depth)
        rows << "ALTDEPTH #{count} #{depth} #{result}"
      end
      rows
    end
  end

  def alternating_scopes
    k = MiniLean::Prelude.new
    n = const("Nat")
    observe = k.declare("observeLambda", pi(pi(n, n), n))
    [8, 16, 128].flat_map do |count|
      wrap = ->(leaf) { lam(n, count.times.reduce(leaf) { |term, _| app(observe, lam(n, term)) }) }
      left = wrap.call(var(count))
      { outer: app(lam(n, var(0)), var(count)), inner: var(0) }.map do |label, body|
        "ALTSCOPE #{count} #{label} #{k.kernel_is_def_eq?(left, wrap.call(body))}"
      end
    end
  end

  def box_cases(counts = [8, 16, 512, 1024])
    base = MiniLean::Prelude.new
    box = const("EtaBox")
    ctor = pi(sort(1), pi(var(0), app(box, var(1))))
    base.inductive({ "EtaBox" => [pi(sort(1), sort(1)), { "EtaBox.mk" => ctor }] }, parameters: 1)
    counts.flat_map do |count|
      k = base.dup
      layers = [const("Nat")]
      count.times { layers << app(box, layers.last) }
      type = layers.pop
      original = k.declare("originalBox", type)
      value = count.times.reduce(original) { |term, _| proj("EtaBox", 0, term) }
      rebuild = ->(leaf) { layers.reduce(leaf) { |term, t| app(const("EtaBox.mk"), t, term) } }
      rebuilt = rebuild.call(value)
      pairs = { left: [original, rebuilt], right: [rebuilt, original], wrong: [original, rebuild.call(nat(0))] }
      rows = pairs.map do |label, (a, b)|
        "BOXETA #{count} #{label} #{k.kernel_is_def_eq?(a, b)}"
      end

      index = k.declare("boxOn", pi(type, sort(1)))
      witness = k.declare("boxWitness", app(index, original))
      lower = count / 8
      [lower, lower + 1].each do |depth|
        result = registration(k, app(index, rebuilt), witness, depth)
        rows << "BOXDEPTH #{count} #{depth} #{result}"
      end
      rows
    end
  end

  def registration(k, type, witness, depth)
    k.add_decl_core(:definition, name: "etaResult", type: type, value: witness,
                    hint: :opaque, max_rec_depth: depth)
    "ok"
  rescue MiniLean::DepthExceeded
    "depth"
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
        result = registration(k, app(index, expanded), witness, depth)
        rows << "ETADEPTH #{count} #{depth} #{result}"
      end
      rows
    end
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "Regular.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^(TAGCHAIN|PROOFCHAIN|ALTAPP|ALTDEPTH|ALTSCOPE|BOXETA|BOXDEPTH|ETADEEP|ETADEPTH|PROJ|CALL) /).map(&:strip)
    actual = tag_cases + proof_cases + alternating_cases + alternating_scopes + box_cases + eta_cases + projection_cases + cases
    abort "Lean #{official - actual} Ruby #{actual - official}" unless official == actual
    puts actual
  end
end

RegularProbe.compare if $PROGRAM_NAME == __FILE__
