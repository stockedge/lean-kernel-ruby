# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module LimitProbe
  extend MiniLean::Terms
  module_function

  def run(path)
    output, status = Open3.capture2e("lean", path)
    abort output unless status.success?
    output
  end

  def outcome
    yield
    "ok"
  rescue MiniLean::DepthExceeded
    "depth"
  rescue MiniLean::HeartbeatExceeded
    "timeout"
  rescue MiniLean::Interrupted
    "interrupt"
  rescue MiniLean::Error => error
    return error.message if error.message.include?("has a non positive occurrence")
    raise unless error.kind == :declTypeMismatch
    "mismatch"
  end

  def wide_limits
    kernel = MiniLean::Prelude.new
    value = 48.times.reduce(const("Nat.zero")) { |term, _| app(const("Nat.succ"), term) }
    modulus = 1 << 64
    cases = [[0, (1 << 60) + 1], [0, modulus], [0, modulus + 1], [modulus, 0], [modulus + 1, 0]]
    cases.map do |beats, depth|
      result = outcome do
        kernel.add_decl_core(:definition, name: "wideBudget", type: const("Nat"), value: value,
                             hint: :opaque, max_heartbeats: beats, max_rec_depth: depth)
      end
      "WIDE #{beats} #{depth} #{result}"
    end
  end

  def expression_costs
    k = MiniLean::Prelude.new
    n, x, z = const("Nat"), var(0), nat(0)
    k.declare("combine", pi(n, pi(n, n)))
    prop = const("ProbeProp")
    k.declare("ProbeProp", sort(0))
    borrowed = ["mdata", { borrowed: true }, n]
    k = k.add_decl_without_checking(:axiom, name: "Nat.add", type: pi(borrowed, pi(borrowed, n)))
    succ = app(const("Nat.succ"), z)
    twice = ->(a) { app(const("combine"), a, a) }
    successor = app(const("Nat.succ"), x)
    use_local = ->(body) { app(lam(n, body), z) }
    fn, id = pi(n, n), lam(n, x)
    tag = ->(term) { ["mdata", { flag: true }, term] }
    tagged = tag.call(tag.call(succ))
    call_fn = ->(domain) { [pi(domain, n), lam(domain, app(x, z))] }
    let_fn = bind(sort(1), fn, x)
    wrapped = bind(n, z, let_fn)
    dependent = bind(sort(1), fn, bind(sort(1), x, x))
    beta_fn = app(lam(sort(1), x), fn)
    call_both = lambda do |a, b|
      body = app(const("combine"), app(var(1), z), app(x, z))
      [pi(a, pi(b, n)), lam(a, lam(b, body))]
    end
    first_type = lam(sort(1), lam(sort(1), var(1)))
    calls = app(const("combine"), app(x, z), app(x, nat(1)))
    scoped_calls = lambda do |domain, inner_first|
      outer = app(x, z)
      inner = use_local.call(app(var(1), nat(1)))
      args = inner_first ? [inner, outer] : [outer, inner]
      [pi(n, pi(domain, n)), lam(n, lam(domain, app(const("combine"), *args)))]
    end
    open_let = bind(n, x, fn)
    open_beta = app(lam(n, fn), x)
    cases = {
      letFn: call_fn.call(let_fn), betaFn: call_fn.call(beta_fn),
      nestedLetFn: call_fn.call(bind(sort(1), let_fn, x)),
      tagAfterBeta: call_fn.call(app(lam(sort(1), tag.call(x)), fn)),
      reuseLetFn: [pi(let_fn, n), lam(let_fn, calls)],
      reuseBetaFn: [pi(beta_fn, n), lam(beta_fn, calls)],
      sharedDomain: call_both.call(let_fn, let_fn),
      letInnerFirst: call_both.call(let_fn, wrapped),
      letOuterFirst: call_both.call(wrapped, let_fn),
      innerSubst: call_both.call(dependent, let_fn),
      letDomainName: call_both.call(let_fn, bind(sort(1), fn, x, name: "U")),
      letDomainFlag: call_both.call(let_fn, bind(sort(1), fn, x, nondep: true)),
      betaDomainName: call_both.call(beta_fn, app(lam(sort(1), x, name: "U"), fn)),
      openLetOuter: scoped_calls.call(open_let, false),
      openLetInner: scoped_calls.call(open_let, true),
      openBetaOuter: scoped_calls.call(open_beta, false),
      openBetaInner: scoped_calls.call(open_beta, true),
      twoArgBeta: call_fn.call(app(first_type, fn, n)),
      bareFn: call_fn.call(fn), taggedFn: call_fn.call(tag.call(fn)),
      doubleTaggedFn: call_fn.call(tag.call(tag.call(fn))),
                 simpleCombine: [n, app(const("combine"), z, z)],
                 simpleNatAdd: [n, app(const("Nat.add"), z, z)],
                 lambda: [fn, id], apply: [n, app(id, z)], let: [n, bind(n, succ, x)],
      shared: [n, twice.call(succ)], nested: [n, twice.call(twice.call(succ))],
      letShared: [n, bind(n, succ, twice.call(succ))],
      body: [fn, lam(n, twice.call(app(const("Nat.succ"), x)))],
      distinctLocals: [n, app(const("combine"), use_local.call(successor),
                             use_local.call(twice.call(successor)))],
      outerReuse: [fn, lam(n, app(const("combine"), successor,
                                use_local.call(app(const("Nat.succ"), var(1)))))],
      renamed: [n, app(const("combine"), use_local.call(successor),
                       app(lam(n, successor, name: "y"), z))],
      implicitBinder: [n, app(const("combine"), use_local.call(successor),
                              app(lam(n, successor, name: "x", info: :implicit), z))],
      renamedLet: [n, app(const("combine"), bind(n, succ, successor),
                          bind(n, succ, successor, name: "y"))],
      nondepLet: [n, app(const("combine"), bind(n, succ, successor),
                         bind(n, succ, successor, name: "x", nondep: true))],
      changedLet: [n, app(const("combine"), bind(n, succ, successor),
                          bind(n, z, successor, name: "y"))],
      shadow: [n, bind(n, succ, bind(n, succ, x))],
      dependent: [pi(sort(1), pi(x, var(1))), lam(sort(1), lam(x, x))],
      borrowed: [n, app(const("Nat.add"), succ, succ)],
      innerFirst: [n, app(const("combine"), tagged, tag.call(tagged))],
      outerFirst: [n, app(const("combine"), tag.call(tagged), tagged)],
      sameTag: [n, twice.call(tagged)],
      twoDomains: [pi(n, pi(tag.call(n), n)), lam(n, lam(tag.call(n), x))],
      taggedType: [pi(tag.call(n), n), lam(tag.call(n), x)],
      opaqueId: [pi(tag.call(n), tag.call(n)), lam(tag.call(n), x), :opaque],
      proofId: [pi(prop, prop), lam(prop, x), :theorem],
      taggedProof: [pi(tag.call(prop), tag.call(prop)), lam(tag.call(prop), x), :theorem]
    }
    declarations = cases.map do |label, (type, value, kind)|
      kind ||= :definition
      decl = { name: "beatProbe", type: type, value: value }
      decl[:hint] = :opaque if kind == :definition
      [label, kind, decl]
    end
    groups = { singleUnsafe: [:unsafe, 1], sharedUnsafe: [:unsafe, 2], sharedPartial: [:partial, 3] }
    groups.each do |label, (safety, count)|
      members = %w[probeA probeB probeC].take(count).map do |name|
        { name: name, type: pi(tag.call(n), tag.call(n)), value: lam(tag.call(n), x),
          hint: :opaque, safety: safety }
      end
      declarations << [label, :mutual, { members: members }]
    end
    declarations.map do |label, kind, decl|
      measure_cost(k, label, kind, decl)
    end + heartbeat_cache_costs + recursor_costs + projection_costs + delta_costs + eta_costs + level_costs + numeral_costs + inductive_costs
  end

  # キャッシュ済み定数、入れ子let、射影を一つの検査式に重ねて測る。
  def heartbeat_cache_costs
    k = MiniLean::Prelude.new
    n = const("Nat")
    pair_type = const("HeartbeatPair")
    k.inductive({ "HeartbeatPair" => [sort(1), {
      "HeartbeatPair.mk" => pi(n, pi(n, pair_type))
    }] })
    k.declare("heartbeatAlias", n, app(const("Nat.succ"), nat(0)))
    alias_value = const("heartbeatAlias")
    add = ->(left, right) { app(const("Nat.add"), left, right) }
    succ = ->(value) { app(const("Nat.succ"), value) }
    pair = ->(left, right) { app(const("HeartbeatPair.mk"), left, right) }
    field = ->(index, value) { proj("HeartbeatPair", index, value) }
    nest = ->(value) { add.call(add.call(value, value), add.call(value, value)) }
    cases = {
      cacheNestedLet: bind(n, add.call(alias_value, alias_value),
        bind(n, add.call(var(0), var(0)), add.call(var(0), var(0)), name: "y"), name: "x"),
      cacheLetProjection: bind(pair_type, pair.call(add.call(alias_value, alias_value), add.call(alias_value, alias_value)),
        bind(n, field.call(0, var(0)), add.call(var(0), field.call(1, var(1))), name: "x"), name: "p"),
      cacheProjectionAlias: bind(pair_type, pair.call(alias_value, succ.call(alias_value)),
        add.call(field.call(0, var(0)), field.call(1, var(0))), name: "p"),
      cacheSingleProjection: bind(pair_type, pair.call(alias_value, succ.call(alias_value)),
        field.call(0, var(0)), name: "p"),
      cacheProjectionSame: bind(pair_type, pair.call(alias_value, succ.call(alias_value)),
        add.call(field.call(0, var(0)), field.call(0, var(0))), name: "p"),
      cacheProjectionReuse: bind(pair_type, pair.call(alias_value, succ.call(alias_value)),
        add.call(add.call(field.call(0, var(0)), field.call(1, var(0))),
                 add.call(field.call(0, var(0)), field.call(1, var(0)))), name: "p"),
      cacheBetaProjection: app(lam(pair_type,
        add.call(field.call(0, var(0)), field.call(1, var(0))), name: "p"),
        pair.call(add.call(alias_value, alias_value), add.call(alias_value, alias_value))),
      cacheReusedProjection: bind(pair_type,
        pair.call(add.call(alias_value, alias_value), add.call(alias_value, alias_value)),
        add.call(add.call(field.call(0, var(0)), field.call(1, var(0))),
                 add.call(field.call(0, var(0)), field.call(1, var(0)))), name: "p")
    }
    cases.map do |label, value|
      measure_cost(k, label, :definition,
                   { name: "beatProbe", type: n, value: value, hint: :opaque })
    end
  end

  def inductive_costs
    k = MiniLean::Checker.new(lean_nat: true)
    k.polymorphic("Nat", [], sort(1))
    tree = const("BeatTree")
    n = const("Nat")
    with_field = ->(field) { [sort(1), { "BeatTree.mk" => pi(field, tree) }] }
    k.polymorphic("outParam", [:u], pi(sort(:u), sort(:u)), lam(sort(:u), var(0)), hint: 1)
    annotated = ->(field) { with_field.call(app(const("outParam", 1), field)) }
    unit = { "BeatTree.mk" => tree }
    cases = {
      "outField" => annotated.call(n),
      "outChild" => annotated.call(tree),
      "outFunction" => annotated.call(pi(n, tree)),
      "functionField" => with_field.call(pi(n, n)),
      "functionChild" => with_field.call(pi(n, tree)),
      "binaryChild" => with_field.call(pi(n, pi(n, tree))),
      "negativeChild" => with_field.call(pi(tree, n)),
      "doubleNegative" => with_field.call(pi(pi(tree, n), n)),
      "indField" => [sort(1), { "BeatTree.mk" => pi(const("Nat"), tree) }],
      "indRec" => [sort(1), { "BeatTree.mk" => pi(tree, tree) }],
      "indEmpty" => [sort(1), {}],
      "indEmptyProp" => [sort(0), {}],
      "indEmptyIndex" => [pi(const("Nat"), sort(1)), {}],
      "indUnit" => [sort(1), unit],
      "indTrue" => [sort(0), unit],
      "indBool" => [sort(1), { "BeatTree.a" => tree, "BeatTree.b" => tree }]
    }
    cases.map do |label, family|
      measure_cost(k, label, :inductive, { families: { "BeatTree" => family } })
    end + parameter_costs(k, tree) + predicate_cases do |checker, label, decl|
      measure_cost(checker, label, :inductive, decl)
    end
  end

  def predicate_cases
    k = MiniLean::Checker.new(lean_nat: true)
    tree = const("BeatTree")
    n = const("Nat")
    k.polymorphic("Nat", [], sort(1))
    k.polymorphic("outParam", [:u], pi(sort(:u), sort(:u)), lam(sort(:u), var(0)), hint: 1)
    k.polymorphic("probeMap", [], pi(n, n))
    k.polymorphic("ProbeProp", [], sort(0))
    indexed = pi(n, sort(0))
    cases = {
      "propHidden" => [sort(0), pi(n, tree)],
      "propHiddenPair" => [sort(0), pi(n, pi(n, tree))],
      "propProof" => [sort(0), pi(const("ProbeProp"), tree)],
      "propIndex" => [indexed, pi(n, app(tree, var(0)))],
      "propMapped" => [indexed, pi(n, app(tree, app(const("probeMap"), var(0))))],
      "propOut" => [sort(0), pi(app(const("outParam", 1), n), tree)]
    }
    cases.map do |label, (header, ctor)|
      family = [header, { "BeatTree.mk" => ctor }]
      yield k, label, { families: { "BeatTree" => family } }
    end
  end

  def elimination_levels
    predicate_cases do |k, label, decl|
      checked = k.add_decl_core(:inductive, **decl)
      "ELIM #{label} #{checked.find_constant('BeatTree.rec').levels.size}"
    end
  end

  def parameter_costs(k, tree)
    header = pi(sort(1), sort(1))
    leaf = pi(sort(1), app(tree, var(0)))
    box = pi(sort(1), pi(var(0), app(tree, var(1))))
    node = pi(sort(1), pi(app(tree, var(0)), app(tree, var(1))))
    cases = {
      "paramEmpty" => {},
      "paramLeaf" => { "BeatTree.leaf" => leaf },
      "paramBox" => { "BeatTree.box" => box },
      "paramNode" => { "BeatTree.node" => node }
    }
    rows = cases.map do |label, constructors|
      families = { "BeatTree" => [header, constructors] }
      measure_cost(k, label, :inductive, { parameters: 1, families: families })
    end
    mutual = { "BeatTree" => [header, {}], "BeatForest" => [header, {}] }
    rows << measure_cost(k, "paramMutual", :inductive, { parameters: 1, families: mutual })
  end

  # Lean ソースの 0 は OfNat.ofNat と辞書を含む。比較相手には生のリテラルを使う。
  def numeral_costs
    k = MiniLean::Prelude.new
    n = const("Nat")
    zero = app(const("OfNat.ofNat", 0), n, nat(0), app(const("instOfNatNat"), nat(0)))
    k.polymorphic("ProbeAt", [:u], pi(n, sort(MiniLean::Levels.succ(:u))))
    k.polymorphic("numWitness", [:u], app(const("ProbeAt", :u), zero))
    uv = [:max, :u, :v]
    { same: uv, flipped: [:max, :v, :u], different: :u }.map do |label, level|
      decl = { name: "beatProbe", levels: %i[u v], type: app(const("ProbeAt", level), nat(0)),
               hint: :opaque, value: const("numWitness", uv) }
      measure_cost(k, "#{label}Numeral", :definition, decl)
    end
  end

  def level_costs
    k = MiniLean::Checker.new(lean_nat: true)
    universe = sort(MiniLean::Levels.succ(:u))
    k.polymorphic("Nat", [], sort(1))
    k.polymorphic("ProbeLevel", [:u], universe)
    n = const("Nat")
    k.definition("ProbeErase", pi(universe, sort(1)), lam(universe, n), levels: [:u], hint: 1)
    k.definition("ProbeEraseAlias", pi(universe, sort(1)),
                 lam(universe, app(const("ProbeErase", :u), var(0))), levels: [:u], hint: 2)
    both = lambda do |a, b|
      pi(app(const("ProbeErase", a), const("ProbeLevel", a)),
         app(const("ProbeEraseAlias", b), const("ProbeLevel", b)))
    end
    k.polymorphic("levelWitness", [:u], const("ProbeLevel", :u))
    k.polymorphic("ProbeAt", [:u], pi(const("Nat"), universe))
    zero = const("Nat.zero")
    k.polymorphic("Nat.zero", [], const("Nat"))
    k.polymorphic("atWitness", [:u], app(const("ProbeAt", :u), zero))
    uv = [:max, :u, :v]
    { same: uv, flipped: [:max, :v, :u], different: :u }.flat_map do |label, level|
      cases = { Level: [const("ProbeLevel", level), "levelWitness"],
                At: [app(const("ProbeAt", level), zero), "atWitness"],
                Literal: [app(const("ProbeAt", level), nat(0)), "atWitness"] }
      erase = { name: "beatProbe", levels: %i[u v], hint: :opaque,
                type: pi(both.call(level, uv), n), value: lam(both.call(uv, level), nat(0)) }
      rows = cases.map do |suffix, (type, witness)|
        decl = { name: "beatProbe", levels: %i[u v], type: type, hint: :opaque, value: const(witness, uv) }
        measure_cost(k, "#{label}#{suffix}", :definition, decl)
      end
      rows << measure_cost(k, "#{label}Erase", :definition, erase)
    end
  end

  def eta_costs
    k = MiniLean::Checker.new(lean_nat: true)
    n = const("Nat")
    k.polymorphic("Nat", [], sort(1))
    k.polymorphic("probeMap", [], pi(n, n))
    k.polymorphic("ProbeOn", [], pi(pi(n, n), sort(1)))
    plain = app(const("ProbeOn"), const("probeMap"))
    expanded = app(const("ProbeOn"), lam(n, app(const("probeMap"), var(0))))
    k.polymorphic("plainMap", [], plain)
    k.polymorphic("expandedMap", [], expanded)
    cases = { etaRight: [expanded, const("plainMap")], etaLeft: [plain, const("expandedMap")] }
    cases.map do |label, (type, value)|
      decl = { name: "beatProbe", type: type, hint: :opaque, value: value }
      measure_cost(k, label, :definition, decl)
    end
  end

  def delta_costs
    k = MiniLean::Checker.new(lean_nat: true)
    n = const("Nat")
    k.polymorphic("Nat", [], sort(1))
    type = pi(n, sort(1))
    k.definition("ProbeFn", type, lam(n, pi(n, n)))
    k.definition("ProbeOuter", type, lam(n, app(const("ProbeFn"), var(0))))
    k.definition("ProbeAlias", type, const("ProbeOuter"))
    k.definition("ProbeArrow", sort(1), pi(n, n))
    k.definition("ProbeNat", sort(1), n)
    named = pi(const("ProbeNat"), const("ProbeNat"))
    k.definition("ProbeNamedArrow", sort(1), named)
    k.definition("ProbeConstant", type, lam(n, const("ProbeArrow")))
    names = { deltaOne: "ProbeFn", deltaTwo: "ProbeOuter", deltaAlias: "ProbeAlias",
              deltaConstant: "ProbeConstant" }
    calls = names.map do |label, name|
      domain = app(const(name), nat(0))
      decl = { name: "beatProbe", type: pi(domain, n), hint: :opaque,
               value: lam(domain, app(var(0), nat(0))) }
      measure_cost(k, label, :definition, decl)
    end
    # 推論した Nat → Nat と宣言された別名を比較する。展開するのは別名側だけ。
    comparisons = { compareArrow: const("ProbeArrow"), compareAlias: app(const("ProbeAlias"), nat(0)),
                    compareConstant: app(const("ProbeConstant"), nat(0)),
                    namedArrow: const("ProbeNamedArrow"),
                    betaNamedArrow: app(lam(sort(1), var(0)), named) }
    calls + comparisons.map do |label, expected|
      decl = { name: "beatProbe", type: expected, hint: :opaque, value: lam(n, var(0)) }
      measure_cost(k, label, :definition, decl)
    end + scoped_pair_costs(k, n)
  end

  def scoped_pair_costs(k, n)
    k.polymorphic("combine", [], pi(n, pi(n, n)))
    k.polymorphic("useProbeFn", [], pi(n, pi(app(const("ProbeFn"), var(0)), n)))
    use = const("useProbeFn")
    first = app(use, var(0), lam(n, var(0)))
    second = ->(i) { app(lam(n, app(use, i, lam(n, nat(0)))), nat(0)) }
    nested = second.call(var(1))
    cases = { sameOuter: [first, nested], sameInner: [nested, first],
              differentLocal: [first, second.call(var(0))] }
    cases.map do |label, args|
      body = lam(n, app(const("combine"), *args))
      decl = { name: "beatProbe", type: pi(n, n), hint: :opaque, value: body }
      measure_cost(k, label, :definition, decl)
    end
  end

  def projection_costs
    k = MiniLean::Checker.new(lean_nat: true)
    n = const("Nat")
    k.polymorphic("Nat", [], sort(1))
    pair = const("ProbeTypes")
    ctor = pi(sort(1), pi(sort(1), pair))
    k.inductive({ "ProbeTypes" => [sort(2), { "ProbeTypes.mk" => ctor }] })
    holder = pi(pair, const("ProbeHolder"))
    k.inductive({ "ProbeHolder" => [sort(2), { "ProbeHolder.mk" => holder }] })
    fn = pi(n, n)
    types = app(const("ProbeTypes.mk"), fn, ["mdata", { flag: true }, fn])
    item = proj("ProbeHolder", 0, app(const("ProbeHolder.mk"), types))
    shared = pi(proj("ProbeTypes", 0, item), proj("ProbeTypes", 1, item))
    domains = { projFirst: proj("ProbeTypes", 0, types), projTagged: proj("ProbeTypes", 1, types),
                projNested: proj("ProbeTypes", 0, item), projShared: shared }
    calls = domains.map do |label, domain|
      body = label == :projShared ? nat(0) : app(var(0), nat(0))
      decl = { name: "beatProbe", type: pi(domain, n), hint: :opaque, value: lam(domain, body) }
      measure_cost(k, label, :definition, decl)
    end
    # 射影で取り出した型の内側の let を、次の引数でも使う。
    k.polymorphic("combine", [], pi(n, pi(n, n)))
    inner = bind(sort(1), fn, var(0))
    wrapped = bind(n, nat(0), inner)
    first = proj("ProbeTypes", 0, app(const("ProbeTypes.mk"), wrapped, fn))
    body = app(const("combine"), app(var(1), nat(0)), app(var(0), nat(0)))
    decl = { name: "beatProbe", type: pi(first, pi(inner, n)), hint: :opaque,
             value: lam(first, lam(inner, body)) }
    calls << measure_cost(k, :projLet, :definition, decl)
    calls + unit_costs(k, n) + record_costs(k, pair)
  end

  def unit_costs(k, n)
    unit = const("ProbeUnit")
    k.inductive({ "ProbeUnit" => [sort(1), { "ProbeUnit.mk" => unit }] })
    k.definition("UnitAlias", sort(1), unit)
    k.polymorphic("unitA", [], unit)
    k.polymorphic("unitB", [], const("UnitAlias"))
    k.polymorphic("unitC", [], const("UnitAlias"))
    k.polymorphic("UnitIndex", [], pi(const("UnitAlias"), sort(1)))
    arrow = ->(name, result) { pi(app(const("UnitIndex"), const(name)), result) }
    cases = { unitForward: %w[unitA unitB], unitReverse: %w[unitB unitA],
              unitSame: %w[unitA unitA], unitBothAliases: %w[unitB unitC] }
    cases.map do |label, (a, b)|
      type = pi(arrow.call(a, unit), n)
      value = lam(arrow.call(b, const("UnitAlias")), nat(0))
      measure_cost(k, label, :definition, { name: "beatProbe", type: type, hint: :opaque, value: value })
    end
  end

  def record_costs(k, pair)
    value = const("probePair")
    index = const("IndexedByPair")
    k.polymorphic("probePair", [], pair)
    k.polymorphic("otherPair", [], pair)
    k.polymorphic("IndexedByPair", [], pi(pair, sort(1)))
    k.polymorphic("pairWitness", [], app(index, value))
    k.definition("pairAlias", pair, value)
    n = const("Nat")
    k.definition("concretePair", pair, app(const("ProbeTypes.mk"), n, n))
    k.definition("ProbeNat", sort(1), n)
    named = const("ProbeNat")
    k.definition("namedPair", pair, app(const("ProbeTypes.mk"), named, named))
    k.definition("mixedPair", pair, app(const("ProbeTypes.mk"), named, n))
    k.definition("differentTail", pair, app(const("ProbeTypes.mk"), n, pi(n, n)))
    k.definition("differentHead", pair, app(const("ProbeTypes.mk"), pi(n, n), n))
    arrow = lambda do |name, result|
      pi(proj("ProbeTypes", 0, const(name)), result || proj("ProbeTypes", 1, const(name)))
    end
    compare_pair = lambda do |name, result = nil, expected = nil|
      [pi(arrow.call(name, result), n), lam(arrow.call("concretePair", expected), nat(0))]
    end
    first = proj("ProbeTypes", 0, value)
    k.definition("ProbeTypes.first", pi(pair, sort(1)), lam(pair, proj("ProbeTypes", 0, var(0))))
    k.polymorphic("firstWitness", [], app(const("ProbeTypes.first"), value))
    rebuilt = app(const("ProbeTypes.mk"), first, proj("ProbeTypes", 1, value))
    tagged = ->(name) { proj("ProbeTypes", 0, ["mdata", { flag: true }, const(name)]) }
    tagged_field = ->(a, b) { [pi(tagged.call(a), n), lam(tagged.call(b), nat(0))] }
    cases = { pairEta: [app(index, rebuilt), const("pairWitness")],
              pairAlias: [app(index, const("pairAlias")), const("pairWitness")],
              fieldAlias: [proj("ProbeTypes", 0, const("pairAlias")), const("firstWitness")],
              fieldNat: [proj("ProbeTypes", 0, const("concretePair")), nat(0)],
              taggedAlias: tagged_field.call("pairAlias", "probePair"),
              taggedOther: tagged_field.call("otherPair", "probePair"),
              taggedMixed: tagged_field.call("namedPair", "mixedPair"),
              taggedDifferentTail: tagged_field.call("differentTail", "concretePair"),
              taggedDifferentHead: tagged_field.call("differentHead", "concretePair"),
              pairRepeat: compare_pair.call("namedPair"),
              pairMixed: compare_pair.call("mixedPair"),
              fieldThenDirect: compare_pair.call("namedPair", named, n),
              otherPair: [proj("ProbeTypes", 0, const("otherPair")), const("firstWitness")],
              otherField: [proj("ProbeTypes", 1, value), const("firstWitness")],
              unknownFieldType: [first, nat(0)] }
    cases.map do |label, (type, witness)|
      decl = { name: "beatProbe", type: type, hint: :opaque, value: witness }
      measure_cost(k, label, :definition, decl)
    end
  end

  # モジュール再検査と同じ簡約経路で、関数型を返す再帰子を測る。
  def recursor_costs
    k = MiniLean::Checker.new(lean_nat: true)
    n, bool = const("Nat"), const("Bool")
    k.inductive({ "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n) }] })
    k.inductive({ "Bool" => [sort(1), { "Bool.false" => bool, "Bool.true" => bool }] })
    fn = pi(n, n)
    choose = app(const("Bool.rec", 2), lam(bool, sort(1)))
    on, off = const("Bool.true"), const("Bool.false")
    left = app(choose, fn, n, off)
    carry = lam(n, lam(sort(1), var(0)))
    nat_type = app(const("Nat.rec", 2), lam(n, sort(1)), fn, carry)
    predicate = const("ProbeK")
    at_zero = app(predicate, const("Nat.zero"))
    k.inductive({ "ProbeK" => [pi(n, sort(0)), { "ProbeK.intro" => at_zero }] })
    k.polymorphic("probeKProof", [], at_zero)
    motive = lam(n, lam(app(predicate, var(0)), sort(1)))
    k_type = app(const("ProbeK.rec", 2), motive, fn, const("Nat.zero"))
    box = const("ProbeBox")
    k.inductive({ "ProbeBox" => [sort(1), { "ProbeBox.mk" => pi(n, box) }] })
    k.polymorphic("probeBox", [], box)
    box_type = app(const("ProbeBox.rec", 2), lam(box, sort(1)), lam(n, fn))
    domains = { recFalse: left, recTrue: app(choose, n, fn, on),
                recTwice: app(choose, n, left, on),
                recTagged: app(choose, n, ["mdata", { flag: true }, fn], on),
                natRecZero: app(nat_type, nat(0)), natRecCtor: app(nat_type, const("Nat.zero")),
                natRecOne: app(nat_type, nat(1)), natRecSucc: app(nat_type, app(const("Nat.succ"), nat(0))),
                natRecThree: app(nat_type, nat(3)),
                kCtor: app(k_type, const("ProbeK.intro")), kProof: app(k_type, const("probeKProof")),
                kUnused: app(k_type, const("probeKProof")),
                boxEta: app(box_type, const("probeBox")),
                boxCtor: app(box_type, app(const("ProbeBox.mk"), nat(0))),
                recUnused: app(choose, n, fn, on) }
    domains.map do |label, domain|
      body = %i[recUnused kUnused].include?(label) ? nat(0) : app(var(0), nat(0))
      decl = { name: "beatProbe", type: pi(domain, n), hint: :opaque, value: lam(domain, body) }
      measure_cost(k, label, :definition, decl)
    end
  end

  def measure_cost(k, label, kind, decl)
    cost, result = Thread.new do
      status = outcome { k.add_decl_core(kind, **decl) }
      [MiniLean::Budget.kernel_counter.total, status]
    end.value
    # 各スレッドの累積カウンタをゼロから始め、境界の両側を検査する。
    [cost - 1, cost].zip(["timeout", result]).each do |limit, expected|
      actual = Thread.new do
        outcome { k.add_decl_core(kind, **decl, max_heartbeats: limit) }
      end.value
      raise "#{label} at #{limit}: expected #{expected}, got #{actual}" unless actual == expected
    end
    "COST #{label} #{cost} #{result}"
  end

  def compare_heartbeats(checker, lines)
    levels = lines.grep(/^ELIM /).map(&:strip)
    actual_levels = elimination_levels
    abort "Lean #{levels} Ruby #{actual_levels}" unless levels == actual_levels
    puts levels
    costs = lines.grep(/^COST /).map(&:strip)
    actual_costs = expression_costs
    abort "Lean #{costs - actual_costs} Ruby #{actual_costs - costs}" unless costs.tally == actual_costs.tally
    puts costs
    expected = lines.grep(/^(SHARED|FRESH) /).map(&:strip)
    shared = Thread.new do
      [1, 1, 2, 4, 0, 5, 7].map do |limit|
        result = outcome do
          checker.add_decl_core(:axiom, name: "beatProbe", type: const("Nat"), max_heartbeats: limit)
        end
        "SHARED #{limit} #{result}"
      end
    end.value
    fresh = [0, 1, 15, 512, 8000].flat_map do |count|
      term = count.times.reduce(const("Nat.zero")) { |arg, _| app(const("Nat.succ"), arg) }
      [3 * count + 2, 3 * count + 3].map do |limit|
        result = Thread.new do
          outcome do
            checker.add_decl_core(:definition, name: "beatProbe", type: const("Nat"), value: term,
                                  hint: :opaque, max_rec_depth: 100_000, max_heartbeats: limit)
          end
        end.value
        "FRESH #{count} #{limit} #{result}"
      end
    end
    actual = shared + fresh
    abort "heartbeat mismatch: #{expected} vs #{actual}" unless actual == expected
    puts actual
  end

  def projected_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.polymorphic("ProbeAt", [:u], pi(n, sort(MiniLean::Levels.succ(:u))))
    index = const("ProbeAt", 1)
    succ = const("Nat.succ")
    [true, false].flat_map do |use_fn|
      name = use_fn ? "OffsetFn" : "OffsetNat"
      field_type = use_fn ? pi(n, n) : n
      ctor = "#{name}.mk"
      k.inductive({ name => [sort(1), { ctor => pi(field_type, const(name)) }] })
      project = ->(arg) { proj(name, 0, app(const(ctor), arg)) }
      projected = project.call(succ)
      term = 1024.times.reduce(nat(0)) do |arg, _|
        use_fn ? app(projected, arg) : project.call(app(succ, arg))
      end
      checked = k.add_decl_core(:axiom, name: "projectionWitness", type: app(index, term))
      [1024, 1025].product([12, 128]).map do |target, depth|
        status = outcome do
          checked.add_decl_core(:definition, name: "offset", type: app(index, nat(target)),
                                value: const("projectionWitness"), hint: :opaque, max_rec_depth: depth)
        end
        "PROJECTED #{use_fn} #{target} #{depth} #{status}"
      end
    end
  end

  def pi_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    [7, 8, 15, 16, 31, 32, 1024].flat_map do |count|
      domain = count.times.reduce(n) { |t, _| pi(t, n) }
      body = count.times.reduce(n) { |t, _| pi(n, ["mdata", { flag: true }, t]) }
      { domain: domain, body: body }.flat_map do |label, type|
        [1, 2, 256].map do |depth|
          status = outcome do
            k.add_decl_core(:axiom, name: "deepPi", type: type, max_rec_depth: depth)
          end
          "PI #{label} #{count} #{depth} #{status}"
        end
      end
    end
  end

  def application_equality_depths(tagged: false)
    label = tagged ? "TAGAPP" : "APPEQ"
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.polymorphic("probeMap", [], pi(n, n))
    k.polymorphic("ProbeAt", [:u], pi(n, sort(MiniLean::Levels.succ(:u))))
    [8, 12, 14, 16, 30, 512, 1024].flat_map do |count|
      lhs, rhs = [nat(0), const("Nat.zero")].map do |base|
        index = count.times.reduce(base) do |term, _|
          arg = tagged ? ["mdata", { flag: true }, term] : term
          app(const("probeMap"), arg)
        end
        app(const("ProbeAt", 0), index)
      end
      [1, 2, 256].map do |depth|
        status = outcome do
          k.add_decl_core(:definition, name: "appEq", type: pi(lhs, n),
                          value: lam(rhs, nat(0)), hint: :opaque, max_rec_depth: depth)
        end
        "#{label} #{count} #{depth} #{status}"
      end
    end
  end

  def tagged_equality_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.definition("ProbeNat", sort(1), n)
    [6, 7, 8, 14, 15, 16, 1024].flat_map do |count|
      %w[domain body].flat_map do |label|
        lhs, rhs = [n, const("ProbeNat")].map do |base|
          count.times.reduce(base) do |term, _|
            tagged = ["mdata", { flag: true }, term]
            label == "domain" ? pi(tagged, n) : pi(n, tagged)
          end
        end
        [1, 2, 256].map do |depth|
          status = outcome do
            k.add_decl_core(:definition, name: "taggedEq", type: pi(lhs, n),
                            value: lam(rhs, nat(0)), hint: :opaque, max_rec_depth: depth)
          end
          "TAGEQ #{label} #{count} #{depth} #{status}"
        end
      end
    end
  end

  def domain_equality_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.definition("ProbeNat", sort(1), n)
    [14, 15, 16, 30, 31, 32, 1024].flat_map do |count|
      lhs = count.times.reduce(n) { |d, _| pi(d, n) }
      rhs = count.times.reduce(const("ProbeNat")) { |d, _| pi(d, n) }
      [1, 2, 256].map do |depth|
        status = outcome do
          k.add_decl_core(:definition, name: "domainEq", type: pi(lhs, n),
                          value: lam(rhs, nat(0)), hint: :opaque, max_rec_depth: depth)
        end
        "DOMEQ #{count} #{depth} #{status}"
      end
    end
  end

  def nested_let_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    [14, 15, 16, 30, 31, 32, 1024].flat_map do |count|
      value = count.times.reduce(nat(0)) { |v, _| bind(n, v, var(0), name: "x") }
      type = count.times.reduce(n) { |t, _| bind(t, nat(0), n, name: "x") }
      { value: [n, value], type: [sort(1), type] }.flat_map do |label, (ty, body)|
        [1, 2, 256].map do |depth|
          status = outcome do
            k.add_decl_core(:definition, name: "letNested", type: ty, value: body,
                            hint: :opaque, max_rec_depth: depth)
          end
          "LETNEST #{label} #{count} #{depth} #{status}"
        end
      end
    end
  end

  def let_sum_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    [6, 7, 8, 14, 15, 16, 1024].flat_map do |count|
      term = count.times.reduce(nat(0)) do |sum, _|
        bind(n, nat(1), app(const("Nat.add"), var(0), sum), name: "x")
      end
      [1, 2, 256].map do |depth|
        status = outcome do
          k.add_decl_core(:definition, name: "letSum", type: n,
                          value: term, hint: :opaque, max_rec_depth: depth)
        end
        "LETSUM #{count} #{depth} #{status}"
      end
    end
  end

  def tagged_depths
    k = MiniLean::Prelude.new
    [7, 8, 15, 16, 1024].flat_map do |count|
      term = count.times.reduce(nat(0)) do |arg, _|
        app(const("Nat.succ"), ["mdata", { flag: true }, arg])
      end
      [1, 2, 256].map do |depth|
        status = outcome do
          k.add_decl_core(:definition, name: "taggedNat", type: const("Nat"),
                          value: term, hint: :opaque, max_rec_depth: depth)
        end
        "TAGGED #{count} #{depth} #{status}"
      end
    end
  end

  def left_depths
    k = MiniLean::Prelude.new
    n = const("Nat")
    [15, 16, 31, 32, 1024].flat_map do |count|
      signature = count.times.reduce(n) { |type, _| pi(n, type) }
      checked = k.add_decl_core(:axiom, name: "manyArgs", type: signature)
      call = app(const("manyArgs"), *Array.new(count, nat(0)))
      [1, 2, 128].map do |depth|
        status = outcome do
          checked.add_decl_core(:definition, name: "manyResult", type: n,
                                value: call, hint: :opaque, max_rec_depth: depth)
        end
        "LEFT #{count} #{depth} #{status}"
      end
    end
  end

  def offset_depths
    k = MiniLean::Prelude.new
    k.polymorphic("ProbeAt", [:u], pi(const("Nat"), sort(MiniLean::Levels.succ(:u))))
    index = const("ProbeAt", 1)
    (8..33).flat_map do |count|
      deep = count.times.reduce(const("Nat.zero")) { |x, _| app(const("Nat.succ"), x) }
      checked = k.add_decl_core(:axiom, name: "offsetWitness", type: app(index, deep))
      [1, 2].map do |depth|
        status = outcome do
          checked.add_decl_core(:definition, name: "offset", type: app(index, nat(count)),
                                value: const("offsetWitness"), hint: :opaque, max_rec_depth: depth)
        end
        "OFFSET #{count} #{depth} #{status}"
      end
    end
  end

  def compare(source)
    generator = source[/^private partial def mkDeepNat .*?\n\n/m]
    abort "missing mkDeepNat" unless generator
    parts = ["import Lean.CoreM", "open Lean", generator, File.read("tools/Limits.lean", encoding: "UTF-8")]
    File.write("tmp/RunLimits.lean", parts.join("\n"), encoding: "UTF-8")
    lines = run("tmp/RunLimits.lean").lines
    wide = lines.grep(/^WIDE /).map(&:strip)
    actual = wide_limits
    abort "USize Lean #{wide} Ruby #{actual}" unless wide == actual
    puts wide
    apps = lines.grep(/^(APPEQ|TAGAPP) /).map(&:strip)
    actual = application_equality_depths + application_equality_depths(tagged: true)
    abort "application Lean #{apps - actual} Ruby #{actual - apps}" unless apps == actual
    puts apps
    tags = lines.grep(/^TAGEQ /).map(&:strip)
    actual = tagged_equality_depths
    abort "tagged Lean #{tags - actual} Ruby #{actual - tags}" unless tags == actual
    puts tags
    domains = lines.grep(/^DOMEQ /).map(&:strip)
    actual = domain_equality_depths
    abort "domain Lean #{domains - actual} Ruby #{actual - domains}" unless domains == actual
    puts domains
    nested = lines.grep(/^LETNEST /).map(&:strip)
    actual = nested_let_depths
    abort "nested let Lean #{nested - actual} Ruby #{actual - nested}" unless nested == actual
    puts nested
    pis = lines.grep(/^PI /).map(&:strip)
    actual = pi_depths
    abort "pi depth Lean #{pis - actual} Ruby #{actual - pis}" unless pis == actual
    puts pis
    sums = lines.grep(/^LETSUM /).map(&:strip)
    actual = let_sum_depths
    abort "let depth Lean #{sums - actual} Ruby #{actual - sums}" unless sums == actual
    puts sums
    tagged = lines.grep(/^TAGGED /).map(&:strip)
    actual = tagged_depths
    abort "tagged depth Lean #{tagged - actual} Ruby #{actual - tagged}" unless tagged == actual
    puts tagged
    left = lines.grep(/^LEFT /).map(&:strip)
    actual = left_depths
    abort "left depth Lean #{left - actual} Ruby #{actual - left}" unless left == actual
    puts left
    offsets = lines.grep(/^OFFSET /).map(&:strip)
    actual = offset_depths
    abort "offset depth Lean #{offsets - actual} Ruby #{actual - offsets}" unless offsets == actual
    puts offsets
    projected = lines.grep(/^PROJECTED /).map(&:strip)
    actual = projected_depths
    abort "projected depth Lean #{projected} Ruby #{actual}" unless projected == actual
    puts projected
    rows = lines.grep(/^(DEPTH|BEATS|BINDER) /)
    abort "missing limit results" unless rows.size == 24
    checker = MiniLean::Prelude.new
    compare_heartbeats(checker, lines)
    rows.each do |line|
      kind, count, limit, expected = line.split
      type = const("Nat")
      if kind == "BINDER"
        term = var(Integer(count) - 1)
        Integer(count).times do
          type = pi(const("Nat"), type)
          term = lam(const("Nat"), term)
        end
      else
        term = const("Nat.zero")
        Integer(count).times { term = app(const("Nat.succ"), term) }
      end
      depth = kind == "BEATS" ? 100_000 : Integer(limit)
      beats = kind == "BEATS" ? Integer(limit) : 0
      actual = outcome do
        checker.add_decl_core(:definition, name: "deep", type: type, value: term, hint: :opaque,
                              max_rec_depth: depth, max_heartbeats: beats)
      end
      abort "#{line.strip} Ruby: #{actual}" unless actual == expected
      puts line
    end

    # 上流の #guard_msgs と assert! が .interrupted を確認する。
    run("tmp/kernelInterrupt.lean")
    actual = outcome do
      checker.add_decl_core(:axiom, name: "test", type: const("Nat"), cancelled: -> { true })
    end
    abort "missing interruption" unless actual == "interrupt"
    puts "CANCEL interrupt"
  end
end
