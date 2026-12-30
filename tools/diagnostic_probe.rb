# frozen_string_literal: true

require "open3"
require "json"
require_relative "../lib/prelude"
require_relative "module_replay"

module DiagnosticProbe
  extend MiniLean::Terms
  module_function

  def cases
    n = const("Nat")
    z = nat(0)
    f = ["fvar", :f]
    m = ["mvar", :m]
    statement = pi(sort(:u), pi(var(0), app(const("Eq", :u), var(1), var(0), var(0)), name: "x"), name: "α")
    proof = lam(sort(:u), lam(var(0), app(const("Eq.refl", :u), var(1), var(0))))
    {
      polyRefl: [statement, proof], polyMismatch: [statement, z], polyNotProp: [sort(:u), proof],
      valid: [n, z], unknown: [n, const("Absent")], duplicate: [n, nil],
      mismatch: [n, n], meta: [n, m], free: [n, f], both: [n, app(f, m)],
      earlyHeaderSafety: [const("Absent"), z], earlyHeaderLevels: [const("Absent"), z],
      sameHeaderSafety: [const("Absent"), z], earlyBodySafety: [n, const("Absent")],
      badHead: [n, app(z, z)], badType: [z, z], badLet: [n, bind(n, n, z, name: "x")],
      badArg: [n, app(const("Nat.succ"), n)], badProj: [n, proj("Nat", 0, z)],
      loose: [n, var(0)], theorem: [n, z], arity: [n, const("Nat", 1)],
      universe: [sort(:u), n], missingRecLevel: [n, const("Nat.rec")]
    }.merge(projection_cases)
  end

  def projection_cases
    n = const("Nat")
    indexed = app(const("ProbeIndexed"), nat(0))
    loop_type = const("ProbeLoop")
    eq_zero = app(const("Eq", 1), n, nat(0), nat(0))
    {
      indexed: ["ProbeIndexed", 0, indexed, n],
      indexedOverflow: ["ProbeIndexed", 1, indexed, n],
      indexedMax: ["ProbeIndexed", 2**63 - 1, indexed, n],
      dependentOverflow: ["ProbeDependent", 2, const("ProbeDependent"), eq_zero],
      recursive: ["ProbeLoop", 0, loop_type, loop_type],
      dependent: ["ProbeDependent", 1, const("ProbeDependent"), eq_zero],
      independent: ["ProbeIndependent", 1, const("ProbeIndependent"), eq_zero]
    }.transform_values do |name, index, domain, result|
      [pi(domain, result), lam(domain, proj(name, index, var(0)), name: "x")]
    end
  end

  def install_projection_types(k)
    n = const("Nat")
    indexed = app(const("ProbeIndexed"), app(const("Nat.succ"), var(0)))
    loop_type = const("ProbeLoop")
    k.inductive({ "ProbeIndexed" => [pi(n, sort(1)), { "ProbeIndexed.mk" => pi(n, indexed) }] })
    k.inductive({ "ProbeLoop" => [sort(1), { "ProbeLoop.mk" => pi(loop_type, loop_type) }] })
    { "ProbeDependent" => var(0), "ProbeIndependent" => nat(0) }.each do |name, arg|
      eq = app(const("Eq", 1), n, arg, arg)
      k.inductive({ name => [sort(0), { "#{name}.mk" => pi(n, pi(eq, const(name))) }] })
    end
  end

  def diagnose(label, type, value)
    k = MiniLean::Prelude.new
    install_projection_types(k) if projection_cases.key?(label)
    if label.to_s.start_with?("poly")
      k.theorem("Probe", type, value, levels: [:u])
    elsif %i[earlyHeaderSafety earlyHeaderLevels sameHeaderSafety earlyBodySafety].include?(label)
      first = { name: "firstProbe", type: type, value: value, safety: :unsafe }
      second = { name: "secondProbe", type: const("Nat"), value: nat(0), safety: :unsafe }
      members = case label
                when :earlyHeaderLevels then [first, second.merge(levels: [:u])]
                when :sameHeaderSafety then [second, first.merge(safety: :partial)]
                else [first, second.merge(safety: :partial)]
                end
      k.add_decl_core(:mutual, members: members)
    elsif %i[mismatch badHead badType badLet badArg badProj].include?(label)
      k.add_decl_core(:definition, name: "Probe", type: type, value: value, hint: :opaque)
    elsif label == :theorem
      k.theorem("Probe", type, value)
    else
      k.declare(label == :duplicate ? "Nat" : "Probe", type, value)
    end
    :ok
  rescue MiniLean::Error => error
    yield error if block_given?
    error.kind
  end

  def mutual_detail
    checker = MiniLean::Prelude.new
    n = const("Nat")
    members = [
      { name: "firstProbe", type: n, value: const("secondProbe"), safety: :unsafe },
      { name: "secondProbe", type: n, value: n, safety: :unsafe }
    ]
    checker.add_decl_core(:mutual, members: members)
    false
  rescue MiniLean::Error => error
    error.declaration == { kind: :mutual, members: members } && error.details.fetch(:actual) == sort(1) &&
      members.all? do |member|
        name = member.fetch(:name)
        error.environment.find_constant(name) && checker.find_constant(name).nil?
      end
  end

  def detail_cases
    n = const("Nat")
    cases.slice(:mismatch, :badHead, :badLet, :badArg, :badProj).map do |label, (type, value)|
      diagnose(label, type, value) do |error|
        info = error.details
        matches = case error.kind
                  when :declTypeMismatch
                    error.declaration == { kind: :definition, name: "Probe", type: type, value: value, hint: :opaque } &&
                      info.fetch(:actual) == sort(1) && error.environment.find_constant("Probe").nil?
                  when :funExpected then info.fetch(:application) == value
                  when :invalidProj then info.fetch(:projection) == value
                  when :letTypeMismatch
                    info.fetch(:name) == "x" && info.fetch(:actual) == sort(1) && info.fetch(:expected) == n
                  when :appTypeMismatch
                    info.fetch(:application) == value && info.fetch(:fun_type) == pi(n, n, name: "n") &&
                      info.fetch(:actual) == sort(1)
                  else raise error
                  end
        break "DETAIL #{label} #{matches}"
      end
    end
  end

  def message_cases
    cases.filter_map do |label, (type, value)|
      message = nil
      diagnose(label, type, value) do |error|
        message = error.official_message
      end
      "MESSAGE #{label} #{JSON.generate(message)}" if message
    end
  end

  def nondep_cases
    checker = MiniLean::Prelude.new
    n = const("Nat")
    z = nat(0)
    [false, true].flat_map do |flag|
      local = checker.assuming(n, z, name: "x", nondep: flag) do |x|
        value = checker.whnf(x)
        [checker.kernel_check(x) == n, value == z, value == x, checker.kernel_is_def_eq_guarded?(x, z)]
      end
      term = bind(n, z, var(0), name: "x", nondep: flag)
      dep = bind(sort(1), n, lam(var(0), var(0), name: "x"), name: "T", nondep: flag)
      result = checker.kernel_check(dep)
      raise "expected dependent result" unless result.first == "let"
      plain = bind(n, z, var(0), name: "x")
      ["LOCAL #{flag} #{local.join(' ')}",
       "LETEXPR #{flag} #{checker.whnf(term) == z} #{!!result[5]} #{term == plain}"]
    end
  end

  def dependent_scope
    bad = app(const("Nat.succ"), var(0))
    body = bind(var(1), var(0), bad, name: "y")
    fn = lam(sort(1), lam(var(0), body, name: "x"), name: "T", info: :implicit)
    MiniLean::Prelude.new.kernel_check(fn)
    false
  rescue MiniLean::Error => error
    raise unless error.kind == :appTypeMismatch
    env, entries, application, _, actual = error.kernel_arguments
    t, x, y = entries
    same = entries.map(&:name) == %w[T x y] && t.info == "implicit" &&
      x.type == t.variable && y.type == t.variable && y.value == x.variable &&
      actual == t.variable && application == app(const("Nat.succ"), y.variable)
    branch = env.in_local_context(entries)
    same && branch.kernel_check(y.variable) == t.variable && branch.whnf(y.variable) == x.variable
  end

  def applied_local
    n = const("Nat")
    MiniLean::Prelude.new.kernel_check(lam(n, app(var(0), nat(0)), name: "x"))
    false
  rescue MiniLean::Error => error
    raise unless error.kind == :funExpected
    env, entries, expr = error.kernel_arguments
    x = entries.fetch(0).variable
    entries.size == 1 && expr == app(x, nat(0)) && env.in_local_context(entries).kernel_check(x) == n
  end

  def binder_cases
    checker = MiniLean::Prelude.new
    n = const("Nat")
    plain = lam(n, var(0), name: "other")
    MiniLean::Terms::BINDER_INFO.map do |info|
      fn = lam(n, var(0), name: "value", info: info)
      kept = checker.kernel_check(fn) == ["pi", n, n, "value", info]
      "BINDER #{info} #{kept} #{checker.kernel_is_def_eq_guarded?(fn, plain)}"
    end
  end

  def error_order
    k = MiniLean::Prelude.new
    k.unsafe_axiom("Restricted", [:w], sort(1))
    nested = sort([:max, [:succ, :u], :v])
    cases = {
      absent: [const("Absent", :u)], extra: [const("Nat", :u)], missing: [const("List")],
      restrictedArity: [const("Restricted", :u, :v)], restrictedLevel: [const("Restricted", :u)],
      undefined: [const("List", :u)], nested: [nested], declared: [nested, [:u]],
      duplicate: [const("Nat"), %i[u v u v]], loose: [app(const("Absent"), var(0))]
    }
    cases[:standalone] = cases.fetch(:loose)
    cases.map do |label, (type, levels)|
      if label == :standalone
        k.kernel_check(type)
      else
        k.add_decl_core(:axiom, name: "Bad", type: type, levels: levels || [])
      end
      "ORDER #{label} ok"
    rescue MiniLean::Error => error
      message = case error.kind
                when :unknownConstant then "unknownConstant #{error.details.fetch(:name)}"
                when :other then error.message
                else error.kind
                end
      "ORDER #{label} #{message}"
    end
  end

  def whnf_budget_cases
    checker = MiniLean::Checker.new
    hole = ["mvar", :hole]
    prop = sort(0)
    identity = lam(prop, var(0))
    numeral = app(const("OfNat.ofNat", 0), const("Nat"), nat(3), app(const("instOfNatNat"), nat(3)))
    terms = {
      hole: hole, annotated: ["mdata", {}, hole], sort: prop, pi: pi(prop, prop),
      bound: var(0), free: ["fvar", :x], nat: nat(3), ofNat: numeral, string: string("abc"),
      lambda: identity, beta: app(identity, hole), const: const("Unknown"),
      let: bind(prop, hole, var(0)), projection: proj("Box", 0, hole)
    }
    terms.map do |name, term|
      # スレッド全体のカウンタを変更せず、使い切った予算だけを再現する。
      checker.with_limits(max_heartbeats: 1, counter: MiniLean::Budget::Counter.new(1)) do
        expected = term.first == "mdata" ? term.last : term
        result = checker.kernel_whnf(term) == expected ? "same" : "changed"
        "#{name} #{result}"
      end
    rescue MiniLean::HeartbeatExceeded
      "#{name} timeout"
    end
  end

  def compare_whnf_budget
    out, status = Open3.capture2e("lean", "--run", File.join(__dir__, "WhnfBudget.lean"))
    abort out unless status.success?
    expected = out.lines.map(&:strip)
    actual = whnf_budget_cases
    abort "whnf budget: #{expected - actual} vs #{actual - expected}" unless actual == expected
    puts "WHNF budget: #{actual.size} cases"
  end

  def hole_cases
    k = MiniLean::Prelude.new
    u = [:mvar, "hole"]
    cases = { term: ["mvar", "hole"], sort: sort(u), nested: sort([:max, :w, [:succ, u]]),
              constant: const("List", u), absent: const("Absent", u),
              mixed: app(["fvar", "x"], sort(u)) }
    cases.map do |label, term|
      check = begin
        k.kernel_check(term) == sort([:succ, u]) ? "succ" : "ok"
      rescue MiniLean::Error => error
        error.kind == :unknownConstant ? "unknown" : error.message
      end
      rejected = begin
        k.add_decl_core(:axiom, name: "Probe", type: term)
        false
      rescue MiniLean::Error => error
        error.kind == :declHasMVars && error.kernel_arguments.drop(1) == ["Probe", term]
      end
      "HOLE #{label} #{rejected} #{check}"
    end
  end

  def compare
    compare_whnf_budget
    out, status = Open3.capture2e("lean", File.join(__dir__, "Diagnostics.lean"))
    abort out unless status.success?
    expected_order = out.lines.grep(/^ORDER /).map(&:strip)
    actual_order = error_order
    abort "error order: #{expected_order - actual_order} vs #{actual_order - expected_order}" unless expected_order == actual_order
    puts expected_order
    holes = out.lines.grep(/^HOLE /).map(&:strip)
    actual_holes = hole_cases
    abort "metavariables: #{holes} vs #{actual_holes}" unless holes == actual_holes
    puts holes
    official = out.lines.grep(/^DIAG /).map(&:strip)
    ruby = cases.map { |label, args| "DIAG #{label} #{diagnose(label, *args)}" }
    abort "Lean only: #{official - ruby}, Ruby only: #{ruby - official}" unless official.sort == ruby.sort
    puts official
    official_messages = out.lines.grep(/^MESSAGE /).map(&:strip)
    ruby_messages = message_cases
    abort "official exception messages: #{official_messages - ruby_messages} vs #{ruby_messages - official_messages}" unless official_messages.sort == ruby_messages.sort
    puts "OFFICIAL MESSAGES #{official_messages.size} cases"
    details = out.lines.grep(/^DETAIL /).map(&:strip)
    actual = detail_cases
    actual.insert(1, "DETAIL mutual #{mutual_detail}")
    expected = %w[mismatch mutual badHead badLet badArg badProj].map { |name| "DETAIL #{name} true" }
    abort "exception details: #{details} vs #{actual}" unless details == expected && actual == expected
    puts details
    binders = out.lines.grep(/^BINDER /).map(&:strip)
    abort "binder mismatch: #{binders} vs #{binder_cases}" unless binders == binder_cases
    puts binders
    scopes = out.lines.grep(/^SCOPE /).map(&:strip)
    expected_scopes = ["SCOPE appliedLocal true", "SCOPE dependent true", "SCOPE recheck true"]
    abort "local context mismatch" unless scopes == expected_scopes && dependent_scope && applied_local
    puts scopes
    local_rows = out.lines.grep(/^(LOCAL|LETEXPR) /).map(&:strip)
    abort "nondep mismatch: #{local_rows} vs #{nondep_cases}" unless local_rows == nondep_cases
    puts local_rows
    fields = out.lines.grep(/^FIELD /).map(&:strip)
    actual = field_cases
    abort "projection fields: #{fields} vs #{actual}" unless fields == actual
    puts fields
    raw = out.lines.grep(/^RAW /).map(&:strip)
    actual = raw_cases
    abort "raw terms: #{raw} vs #{actual}" unless raw == actual
    puts raw
    scope = out.lines.grep(/^SCOPEEQ /).map(&:strip)
    actual = scope_cases
    abort "scope: #{scope} vs #{actual}" unless scope == actual
    puts scope
    errors = out.lines.grep(/^SORTERROR /).map(&:strip)
    actual = sort_error_cases
    abort "sort errors: #{errors} vs #{actual}" unless errors == actual
    puts errors
    bare = out.lines.grep(/^BARE /).map(&:strip)
    abort "empty environment mismatch: #{bare}" unless bare == bare_cases
    puts bare
    branches = out.lines.grep(/^BRANCH /).map(&:strip)
    abort "environment mismatch: #{branches}" unless branches == branch_cases
    puts branches
    counts = out.lines.grep(/^COUNT /).map(&:strip)
    actual = count_cases
    abort "unfold counts: #{counts} vs #{actual}" unless counts == actual
    puts counts
    aliases = out.lines.grep(/^ALIASES /).map(&:strip)
    abort "alias chain mismatch: #{aliases}" unless aliases == [alias_chain(2048)]
    puts aliases
    snapshots = out.lines.grep(/^SNAPSHOT /).map(&:strip)
    abort "snapshot mismatch: #{snapshots}" unless snapshots == snapshot_cases
    puts snapshots
    eager = out.lines.grep(/^EAGER /).map(&:strip)
    actual = eager_cases
    abort "eager reduction: #{eager} vs #{actual}" unless eager.size == 3 && eager == actual
    puts eager
  end

  def type_error_at?(expected)
    yield
    false
  rescue MiniLean::Error => e
    e.kind == :typeExpected && e.kernel_arguments.last == expected
  end

  def sort_error_cases
    k = MiniLean::Prelude.new
    n = const("Nat")
    z = nat(0)
    inner = k.definition("CountAlias", sort(1), n)
    outer = k.definition("CountOuter", sort(1), inner)
    witness = k.declare("countWitness", outer)
    identity = lam(sort(1), lam(var(0), var(0)))
    rec = app(const("Nat.rec", 1), z, z, z)
    { literal: [z, n], alias: [witness, outer] }.map do |label, (arg, expected)|
      major = app(identity, arg, z)
      rec_result = type_error_at?(expected) { k.kernel_whnf(app(rec, major)) }
      eq_result = type_error_at?(expected) { k.kernel_is_def_eq?(major, z) }
      check_result = type_error_at?(arg) { k.kernel_check(pi(arg, n)) }
      "SORTERROR #{label} #{rec_result} #{eq_result} #{check_result}"
    end
  end

  def scope_cases
    k = MiniLean::Prelude.new
    n = const("Nat")
    z = nat(0)
    drop = lam(n, z)
    bad = app(drop, var(0))
    yes = const("Bool.true")
    ignore = lam(n, yes)
    mixed = app(const("Nat.add"), var(0), var(1))
    free = ["fvar", :x]
    cases = { left: [bad, z], right: [z, bad], same: [bad, bad],
              missing: [app(const("Absent"), var(0)), z], let: [bind(n, var(0), z), z],
              bound: [lam(n, bad), drop], outside: [lam(n, app(drop, var(1))), drop],
              reflectLoose: [app(ignore, var(0)), yes],
              mulRight: [z, app(const("Nat.mul"), bad, z)],
              mulLeft: [app(const("Nat.mul"), bad, z), z],
              reflectOuter: [lam(n, app(ignore, var(1))), ignore],
              reflectMixed: [lam(n, app(ignore, mixed)), ignore],
              reflectFree: [app(ignore, free), yes],
              reflectBoth: [app(ignore, app(free, var(0))), yes] }
    cases.map do |label, (a, b)|
      result = begin
        k.kernel_is_def_eq?(a, b)
      rescue MiniLean::Error => e
        e.kind == :other ? e.message : e.kind
      end
      "SCOPEEQ #{label} #{result}"
    end
  end

  def raw_cases
    k = MiniLean::Prelude.new
    zero = const("Nat.zero")
    terms = { unknown: const("NoSuch"), free: ["fvar", :x], loose: var(0), meta: ["mvar", :m],
              arity: const("eagerReduce"), extra: const("eagerReduce", 1, 1),
              level: const("eagerReduce", :u), zero: zero, succ: app(const("Nat.succ"), zero),
              unknownProj: proj("Array", 0, const("NoSuch")) }
    terms.map do |label, term|
      accepted = begin
        k.kernel_check(term)
        true
      rescue MiniLean::Error
        false
      end
      "RAW #{label} #{accepted} #{raw_result(k, term)}"
    end
  end

  def raw_result(k, term)
    value = k.whnf(term)
    return "same" if value == term
    return "identity" if value == lam(sort(:u), lam(var(0), var(0)))
    return "one" if value == nat(1)
    raise "unexpected weak head: #{value.inspect}"
  rescue MiniLean::Error => e
    e.kind
  end

  def field_cases
    k = MiniLean::Prelude.new
    n = const("Nat")
    z = nat(0)
    xs = app(const("List.cons", 0), n, z, app(const("List.nil", 0), n))
    arr = app(const("Array.mk", 0), n, xs)
    terms = { field: proj("Array", 0, arr), missing: proj("Array", 1, arr),
              wrong: proj("String", 0, arr), unknown: proj("Absent", 0, arr),
              many: proj("List", 0, xs), huge: proj("Array", 2**80, arr) }
    terms.map do |label, expr|
      kind = begin
        k.infer(expr)
        :ok
      rescue MiniLean::Error => e
        e.kind
      end
      result = k.whnf(expr)
      "FIELD #{label} #{kind} #{result == expr} #{result == xs} #{result == z}"
    end
  end

  # 展開回数を比較するため、教材用の Nat.rec 版に代えて公式の Nat.brecOn 版を読み込む。
  def eager_cases
    rows, = ModuleReplay.export("Init.Core")
    replay = ModuleReplay.new(ModuleReplay.merge_modules(rows))
    roots = %w[Nat.mul eagerReduce]
    results = replay.run(roots: roots)
    abort "missing eager dependencies" unless roots.all? { |name| results.fetch(name).first == "checked" }
    k = replay.checker
    n = const("Nat")
    k.definition("EagerTwo", pi(n, n), lam(n, nat(2)))
    predicate = k.declare("EagerP", pi(n, sort(0)))
    product = app(const("Nat.mul"), app(const("EagerTwo"), var(0)), nat(3))
    type = app(predicate, product)
    give = k.declare("EagerGive", pi(n, type))
    take = k.declare("EagerTake", pi(app(predicate, nat(6)), n))
    k.enable_diagnostics
    [false, true, false].each_with_index.map do |eager, index|
      k.reset_diagnostics
      proof = app(give, var(0))
      proof = app(const("eagerReduce", 0), type, proof) if eager
      k.definition("TryEager#{index}", pi(n, n), lam(n, app(take, proof)))
      "EAGER #{eager} #{k.unfold_counts.fetch('Nat.mul', 0)}"
    end
  end

  def snapshot_cases
    base = MiniLean::Checker.new
    off = base.get_diagnostics
    on = base.enable_diag.get_diagnostics
    one = on.record_unfold("A")
    [off.record_unfold("A"), on, one, one.record_unfold("A"), one.record_unfold("B")].map do |d|
      counts = d.unfold_counter
      "SNAPSHOT #{d.enabled} #{counts.fetch('A', 0)} #{counts.fetch('B', 0)}"
    end
  end

  def alias_chain(count)
    checker = MiniLean::Prelude.new
    n = const("Nat")
    previous = pi(n, n)
    count.times do |i|
      previous = checker.definition("AliasChain.#{i}", sort(1), previous, hint: 1)
    end
    fn = checker.declare("aliasFn", previous)
    value = app(const("Nat.add"), app(fn, nat(0)), app(fn, nat(1)))
    checker.enable_diagnostics
    result = checker.add_decl_core(:definition, name: "useAlias", type: n, value: value,
                                   max_rec_depth: 1, hint: :opaque)
    counts = result.unfold_counts
    "ALIASES #{count} #{counts.fetch('AliasChain.0')} #{counts.fetch("AliasChain.#{count - 1}")}"
  end

  def count_cases
    off = MiniLean::Prelude.new
    off.definition("CountAlias", sort(1), const("Nat"))
    off.definition("CountOuter", sort(1), const("CountAlias"))
    outer = const("CountOuter")
    off.definition("First", outer, nat(0))
    one = off.extend_environment do |k|
      k.enable_diagnostics
      k.definition("Second", outer, nat(0))
    end
    two = one.add_decl_core(:definition, name: "Third", type: outer, value: nat(0))
    motive = lam(const("Bool"), sort(1))
    choice = app(const("Bool.rec", 2), motive, const("Bool"), const("Nat"), const("Bool.true"))
    rec = two.add_decl_core(:definition, name: "Fourth", type: choice, value: nat(0))
    paused = rec.enable_diag(false)
    reset = rec.reset_diag
    restored = reset.set_diagnostics(one.get_diagnostics)
    [off, one, two, rec, paused, reset, restored].map do |k|
      counts = k.unfold_counts
      values = %w[CountOuter CountAlias Bool.rec].map { |name| counts.fetch(name, 0) }
      "COUNT #{k.diagnostics_enabled?} #{values.join(' ')}"
    end
  end

  def branch_cases
    base = MiniLean::Prelude.new
    add = lambda do |env, n|
      env.add_decl_core(:definition, name: "BranchValue", type: const("Nat"), value: nat(n))
    end
    [base, add.call(base, 1), add.call(base, 2)].map do |env|
      begin
        add.call(env, 3)
        "BRANCH none true"
      rescue MiniLean::Error => e
        raise unless e.kind == :alreadyDeclared
        "BRANCH #{env.whnf(const('BranchValue')).last} false"
      end
    end
  end

  def bare_cases
    k = MiniLean::Checker.new
    terms = { nat: nat(7), str: ["str", "abc"], natType: const("Nat"), strType: const("String") }
    terms.map do |label, term|
      "BARE #{label} #{k.infer(term).fetch(1)}"
    rescue MiniLean::Error => error
      "BARE #{label} #{error.kind}"
    end
  end
end

DiagnosticProbe.compare if $PROGRAM_NAME == __FILE__
