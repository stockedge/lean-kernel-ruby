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
    raise unless e.message.start_with?("invalid occurrence of datatype 'ProbeFamily'")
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
    raise unless e.message == "parameters of all inductive datatypes must match"
    false
  end

  def mutual_level_names
    levels = %i[u u_1]
    left_ty = const("NameMutualLeft", *levels)
    right_ty = const("NameMutualRight", *levels)
    left = [sort([:succ, :u]), { "NameMutualLeft.mk" => pi(right_ty, left_ty) }]
    right = [sort([:succ, :u]), { "NameMutualRight.mk" => pi(left_ty, right_ty) }]
    checker = MiniLean::Checker.new
    checker.inductive({ "NameMutualLeft" => left, "NameMutualRight" => right }, levels: levels)
    %w[NameMutualLeft NameMutualRight].map do |name|
      "PARAM mutualLevels #{name}.rec #{checker.level_params("#{name}.rec").map(&:to_s).join(',')}"
    end
  end

  def field_cases
    k = MiniLean::Prelude.new
    n = const("Nat")
    t = const("FieldTree")
    u = sort(1)
    wrapper = k.declare("FieldWrapper", pi(u, u))
    erased = app(lam(u, n), t)
    k.polymorphic("optParam", [:u], pi(sort(:u), pi(var(0), sort(:u))),
                  lam(sort(:u), lam(var(0), var(1))))
    annotated = app(const("outParam", 1), pi(n, t))
    optional = app(const("optParam", 1), n, app(lam(u, nat(0)), t))
    deep = 2048.times.reduce(t) { |body, _| ["mdata", { flag: true }, body] }
    fields = {
      deep: [deep, t], deepNegative: [pi(deep, n), t],
      annotated: [annotated, t], optional: [optional, t],
      wrapped: [app(wrapper, t), t], negative: [pi(t, n), t], erased: [erased, t],
      negativeErased: [pi(erased, n), t], universe: [u, t], wrong: [n, n],
      order: [pi(t, n), n], positive: [pi(n, t), t]
    }
    fields.flat_map do |label, (field, result)|
      family = [u, { "FieldTree.mk" => pi(n, pi(field, result)) }]
      [false, true].map do |flag|
        prefix = "PARAM field #{label} #{flag}"
        checked = k.add_decl_core(:inductive, families: { "FieldTree" => family }, unsafe: flag, max_rec_depth: 100_000)
        branch = checked.find_constant("FieldTree.rec").type[2][1]
        info = checked.find_constant("FieldTree").details
        "#{prefix} ok #{telescope(branch).first.size} #{info[:recursive]} #{info[:reflexive]}"
      rescue MiniLean::Error => error
        raise unless error.kind == :other
        "#{prefix} #{error.message}"
      end
    end
  end

  def header_cases
    n = const("Nat")
    plain = pi(n, sort(1))
    beta = app(lam(sort(2), var(0)), plain)
    zeta = bind(sort(2), plain, var(0))
    cases = {
      betaFirst: [beta, plain], betaSecond: [plain, beta],
      letFirst: [zeta, plain], letSecond: [plain, zeta], short: [plain, sort(1)],
      wrongDomain: [plain, pi(sort(1), sort(1))], wrongSort: [plain, pi(n, sort(2))]
    }
    cases.map do |label, (left, right)|
      group = { "FirstFamily" => [left, {}], "SecondFamily" => [right, {}] }
      MiniLean::Prelude.new.add_decl_core(:inductive, families: group, parameters: 1)
      "PARAM header #{label} ok"
    rescue MiniLean::Error => error
      raise unless error.kind == :other
      "PARAM header #{label} #{error.message}"
    end
  end

  def fresh_level(params)
    k = MiniLean::Checker.new
    family = sort([:succ, params.first])
    k.inductive({ "FreshLevel" => [family, { "FreshLevel.mk" => const("FreshLevel", *params) }] }, levels: params)
    k.level_params("FreshLevel.rec").first
  rescue MiniLean::Error => e
    raise unless e.message.include?("duplicate universe level parameter")
    "rejected"
  end

  def fresh_levels(params)
    k = MiniLean::Checker.new
    family = sort([:succ, params.first])
    k.inductive({ "FreshLevel" => [family, { "FreshLevel.mk" => const("FreshLevel", *params) }] }, levels: params)
    k.level_params("FreshLevel.rec").map(&:to_s)
  rescue MiniLean::Error => e
    raise unless e.message.include?("duplicate universe level parameter")
    "rejected"
  end

  def evidence_cases
    n = const("Nat")
    x = var(0)
    cases = {
      visible: [n, x], hidden: [n, nat(0)], computed: [n, app(const("Nat.succ"), x)],
      beta: [n, app(lam(n, x), x)], proof: [const("True"), nat(0)]
    }
    cases.map do |label, (domain, index)|
      k = MiniLean::Prelude.new
      k.inductive({ "True" => [sort(0), { "True.intro" => const("True") }] })
      ctor = pi(domain, app(const("Evidence"), index))
      k.inductive({ "Evidence" => [pi(n, sort(0)), { "Evidence.mk" => ctor }] })
      info = k.find_constant("Evidence.rec")
      "PARAM evidence #{label} #{info.levels.size} #{info.details[:k]}"
    end
  end

  def elimination_arity(level)
    k = MiniLean::Checker.new
    levels = MiniLean::Levels.params(level)
    left = [sort(level), { "FirstP.intro" => const("FirstP", *levels) }]
    group = { "FirstP" => left, "SecondP" => [sort(level), {}] }
    k.inductive(group, levels: levels)
    k.level_params("FirstP.rec").length
  end

  def single_recursor(level)
    k = MiniLean::Checker.new
    levels = MiniLean::Levels.params(level)
    left = [sort(level), { "FirstP.intro" => const("FirstP", *levels) }]
    k.inductive({ "FirstP" => left }, levels: levels)
    k.find_constant("FirstP.rec")
  end

  def sibling_visible?
    family = const("Stage")
    domain = app(lam(family, const("Nat")), const("Stage.first"))
    cases = { "Stage.first" => family, "Stage.next" => pi(domain, family) }
    MiniLean::Prelude.new.inductive({ "Stage" => [sort(1), cases] })
    true
  rescue MiniLean::Error => e
    raise unless e.kind == :unknownConstant && e.details[:name] == "Stage.first"
    false
  end

  def wrapped?(label, params)
    n = const("Nat")
    wrap = lam(sort(2), var(0))
    type = pi(n, sort(1))
    result = app(const("Wrapped"), var(0))
    case label
    when :head then type = app(wrap, type)
    when :tail then type = pi(n, app(wrap, sort(1)))
    when :ctor then result = app(lam(sort(1), var(0)), result)
    end
    family = [type, { "Wrapped.mk" => pi(n, result) }]
    MiniLean::Prelude.new.inductive({ "Wrapped" => family }, parameters: params)
    true
  rescue MiniLean::Error
    false
  end

  def hidden?(label, unsafe)
    u = sort(1)
    t = const("Hidden")
    arg = { same: var(0), other: const("Nat"), beta: app(lam(u, var(0)), var(0)) }.fetch(label)
    field = app(lam(u, const("Nat")), app(t, arg))
    type = pi(u, pi(field, app(t, var(1))))
    family = [pi(u, u), { "Hidden.mk" => type }]
    MiniLean::Prelude.new.inductive({ "Hidden" => family }, parameters: 1, unsafe: unsafe)
    true
  rescue MiniLean::Error
    false
  end

  def reserved?(name, label)
    k = MiniLean::Checker.new
    field = k.declare(name, sort(1))
    family = if label == :header
               [pi(field, sort(1)), {}]
             else
               [sort(1), { "Guarded.mk" => pi(field, const("Guarded")) }]
             end
    k.inductive({ "Guarded" => family })
    true
  rescue MiniLean::Error
    false
  end

  def register_nested_index(index)
    t = const("BranchAt")
    n = const("Nat")
    children = app(const("List", 0), app(t, index))
    ctor = pi(n, pi(children, app(t, var(1))))
    family = [pi(n, sort(1)), { "BranchAt.mk" => ctor }]
    MiniLean::Prelude.new.inductive({ "BranchAt" => family })
  end

  def nested_index?(index)
    register_nested_index(index)
    true
  rescue MiniLean::Error
    false
  end

  def invalid_cases
    n = const("Nat")
    family = pi(n, sort(1))
    bad, other = const("Bad"), const("Other")
    cases = {
      maxSmall: [(1 << 63) - 1, sort(1)], large: [1 << 63, sort(1)],
      end: [0, n], endIndex: [0, pi(n, n)],
      domain: [1, family, pi(const("Bool"), n)],
      unknownBeforeDomain: [1, family, pi(const("Bool"), const("Absent"))],
      levels: [0, sort(1), const("Bad", 0)], missing: [1, family, pi(n, bad)],
      firstField: [1, family, pi(n, pi(bad, other)), true],
      firstApp: [1, family, pi(n, app(bad, other)), true],
      reserved: [0, sort(1), const("_nested.Hidden")]
    }
    parent = MiniLean::Prelude.new
    cases.map do |label, (count, header, signature, mutual)|
      constructors = signature ? { "Bad.mk" => signature } : {}
      group = { "Bad" => [header, constructors] }
      group["Other"] = [family, {}] if mutual
      parent.add_decl_core(:inductive, families: group, parameters: count)
      raise "accepted invalid declaration: #{label}"
    rescue MiniLean::Error => e
      result = e.kind == :other ? "other #{e.message}" : e.kind
      "PARAM invalid #{label} #{result}"
    end
  end

  def priority_cases
    type = sort(1)
    header = pi(type, type)
    cases = {
      empty: [0, nil], missing: [1, type],
      wrapped: [1, ["mdata", {}, header]], valid: [1, header],
      unknown: [0, const("Absent")], large: [1 << 63, type],
      reserved: [0, const("_nested.Hidden")]
    }
    parent = MiniLean::Prelude.new
    cases.map do |label, (count, signature)|
      families = signature ? { "ChoiceTest" => [signature, {}] } : {}
      parent.add_decl_core(:inductive, families: families, parameters: count, levels: %i[u u])
      raise "expected a duplicate universe parameter: #{label}"
    rescue MiniLean::Error => e
      raise unless e.kind == :other
      "PARAM priority #{label} #{e.message}"
    end
  end

  def early_cases
    parent = MiniLean::Prelude.new
    type, n = sort(1), const("Nat")
    header = pi(type, type)
    duplicate = %i[u u]
    captured = app(const("List", 0), app(const("Early", *duplicate), var(0)))
    cases = {
      duplicate: ["Early", duplicate, 1, header, n],
      wrapped: ["Early", duplicate, 1, header, ["mdata", {}, pi(type, n)]],
      unknown: ["Early", [], 1, pi(type, const("MissingHeader")), n],
      occupied: ["Nat", [], 1, header, type],
      capture: ["Early", duplicate, 0, pi(n, type), pi(n, pi(captured, n))],
      complete: ["Early", duplicate, 1, header, pi(type, n)]
    }
    cases.map do |label, (name, levels, count, signature, ctor)|
      group = { name => [signature, { "Early.mk" => ctor }] }
      parent.add_decl_core(:inductive, families: group, parameters: count, levels: levels)
      raise "accepted #{label}"
    rescue MiniLean::Error => e
      "PARAM early #{label} #{e.kind == :other ? e.message : e.kind}"
    end
  end

  def snapshot_cases
    parent = MiniLean::Prelude.new
    names = %w[SnapA SnapB SnapA.mk SnapB.mk SnapA.rec SnapB.rec]
    b = const("SnapB")
    cases = { unknown: ["SnapB.mk", const("MissingSnap")], ctor: ["SnapA.mk", b],
              firstRec: ["SnapA.rec", b], lastRec: ["SnapB.rec", b] }
    cases.map do |label, (ctor, type)|
      families = { "SnapA" => [sort(1), { "SnapA.mk" => const("SnapA") }],
                   "SnapB" => [sort(1), { ctor => type }] }
      parent.add_decl_core(:inductive, families: families)
      raise "accepted #{label}"
    rescue MiniLean::Error => error
      raise unless error.kind == (label == :unknown ? :unknownConstant : :alreadyDeclared)
      env, culprit = error.kernel_arguments
      raise "changed input" if names.any? { |name| parent.find_constant(name) }
      kinds = names.map { |name| env.find_constant(name)&.kind || "-" }
      "PARAM snapshot #{label} #{culprit} #{kinds.join(" ")}"
    end
  end

  def scoped_family
    tree = "Tree._@.Demo._hyg.42"
    family = { tree => [sort(1), { "Tree.«_@».Demo._hyg.42.mk" => const(tree) }] }
    child = MiniLean::Prelude.new.add_decl_core(:inductive, families: family)
    rec = child.constant_info("Tree.«_@».Demo._hyg.42.rec")
    "PARAM scoped #{tree} #{rec.name} #{rec.type[2][3]}"
  end

  def root_cases
    parent = MiniLean::Prelude.new
    busy = parent.add_decl_core(:axiom, name: "rec", type: sort(1))
    root = "[anonymous]"
    tree = const(root)
    nested = pi(app(const("List", 0), tree), tree)
    cases = { plain: [parent, "child", tree], nested: [parent, "node", nested],
              ctor: [parent, "rec", tree], same: [parent, root, tree],
              reserved: [busy, "child", tree], quoted: [parent, "«[anonymous]»", tree] }
    cases.map do |label, (env, name, signature)|
      group = { root => [sort(1), { name => signature }] }
      child = env.add_decl_core(:inductive, families: group)
      rec = child.constant_info("rec")
      "PARAM root #{label} #{rec.name} #{rec.details[:motives]} #{child.contains_constant?('rec_1')}"
    rescue MiniLean::Error => e
      raise unless e.kind == :alreadyDeclared
      partial, duplicate = e.kernel_arguments
      "PARAM root #{label} duplicate #{duplicate} #{partial.contains_constant?(root)}"
    end
  end

  def hypothesis_cases
    parent = MiniLean::Prelude.new
    tree = const("NameTree")
    domain = app(const("outParam", 1), tree)
    names = ["[anonymous]", "_", "child", "tree.child", "child.7", "3",
             "tree.«a.b»", "«7»", "«a b»", "x?", "x!", "tree.«_@».child",
             "child._@.Demo._hyg.42", "child.7._@.Demo._hyg.42", "«x._@.y»",
             "_@.Demo._hyg.42", "«»", "«7»._@.Demo._hyg.42", "7._@.Demo._hyg.42",
             "«x.y»._@.Demo._hyg.42", "x.y._@.Demo._hyg.42", "«~#«a.b%BB»._@.Demo._hyg.42",
             "«»._@.Demo._hyg.42", "tree._@.child._@.Demo._hyg.42", "«?a.b»", "«?a».b"]
    names.map do |name|
      field = pi(domain, tree, name: name, info: :implicit)
      group = { "NameTree" => [sort(1), { "NameTree.node" => field }] }
      child = parent.add_decl_core(:inductive, families: group)
      minor = child.constant_info("NameTree.rec").type[2][1]
      ih = minor[2]
      "PARAM ih #{minor[3]} => #{ih[3]} #{minor[4] == 'implicit'} #{ih[4] == 'implicit'} #{minor[1] == tree}"
    end
  end

  def nested_header_cases
    t = sort(1)
    family = pi(t, t)
    forms = { plain: family, let: bind(sort(2), t, family),
              beta: app(lam(sort(2), family), t), tail: pi(t, bind(sort(2), t, t)) }
    forms.flat_map do |label, second|
      k = MiniLean::Checker.new
      k.inductive({ "First" => [family, {}], "Second" => [second, {}] }, parameters: 1)
      tree = const("Tree")
      %w[First Second].map do |name|
        node = pi(app(const(name), tree), tree)
        result = begin
          k.add_decl_core(:inductive, families: { "Tree" => [t, { "Tree.node" => node }] })
          "ok"
        rescue MiniLean::Error => e
          raise unless e.kind == :other
          e.message
        end
        "PARAM nestedHeader #{label} #{name} #{result}"
      end
    end
  end

  def nested_universe_error
    parent = MiniLean::Prelude.new
    box, tree = const("ProbeLargeBox"), const("SmallTree")
    header = pi(sort(1), sort(2))
    intro = pi(sort(1), app(box, var(0)))
    parent.inductive({ "ProbeLargeBox" => [header, { "ProbeLargeBox.mk" => intro }] }, parameters: 1)
    branch = pi(app(box, tree), tree)
    group = { "SmallTree" => [sort(1), { "SmallTree.mk" => branch }] }
    parent.add_decl_core(:inductive, families: group)
    raise "expected universe mismatch"
  rescue MiniLean::Error => e
    raise unless e.kind == :other
    "PARAM indexBox mismatch #{e.message}"
  end

  def index_box_cases
    parent = MiniLean::Prelude.new
    n, type, higher = const("Nat"), sort(1), sort(2)
    index = pi(n, type)
    parent.definition("ProbeIndexAlias", higher, index)
    identity = lam(higher, var(0))
    tails = { plain: index, alias: const("ProbeIndexAlias"), beta: app(identity, index),
              tag: ["mdata", {}, index], let: bind(higher, index, var(0)),
              result: pi(n, app(identity, type)) }
    box, tree = const("IndexBox"), const("IndexTree")
    intro = pi(type, pi(var(0), app(box, var(1), nat(0))))
    branch = pi(app(box, tree, nat(0)), tree)
    tails.map do |label, tail|
      container = { "IndexBox" => [pi(type, tail), { "IndexBox.mk" => intro }] }
      base = parent.add_decl_core(:inductive, families: container, parameters: 1)
      group = { "IndexTree" => [type, { "IndexTree.leaf" => tree, "IndexTree.mk" => branch }] }
      child = base.add_decl_core(:inductive, families: group)
      aux = child.constant_info("IndexTree.rec_1").details
      # 両方の分岐が再帰結果を返す。木 → 箱 → 葉と進んで 7 に戻る。
      motive = lam(n, lam(app(box, tree, var(0)), n))
      pass = ->(domain) { lam(domain, lam(n, var(0))) }
      value = app(const("IndexTree.mk"), app(const("IndexBox.mk"), tree, const("IndexTree.leaf")))
      call = app(const("IndexTree.rec", 1), lam(tree, n), motive, nat(7),
                 pass.call(app(box, tree, nat(0))), pass.call(tree), value)
      typed = child.kernel_is_def_eq?(child.kernel_check(call), n)
      reduced = child.kernel_whnf(call) == nat(7)
      "PARAM indexBox #{label} #{aux[:indices]} #{aux[:motives]} #{aux[:minors]} #{typed} #{reduced}"
    end
  end

  def queue_cases(occupied: false)
    parent = MiniLean::Prelude.new
    header = pi(sort(1), sort(1))
    phantom, box = const("ProbePhantom"), const("ProbeBox")
    parent.inductive({ "ProbePhantom" => [header, {
      "ProbePhantom.mk" => pi(sort(1), app(phantom, var(0)))
    }] }, parameters: 1)
    parent.inductive({ "ProbeBox" => [header, {
      "ProbeBox.mk" => pi(sort(1), pi(var(0), app(box, var(1))))
    }] }, parameters: 1)
    tree = const("QueueTree")
    parent.declare("QueueTree.rec_2", sort(1)) if occupied
    list = app(const("List", 0), tree)
    boxed = app(box, list)
    cases = { unused: [app(phantom, list)], used: [boxed],
              siblings: [boxed, app(phantom, tree)], shared: [boxed, list] }
    cases.map do |label, fields|
      ctor = fields.reverse_each.reduce(tree) { |result, field| pi(field, result) }
      group = { "QueueTree" => [sort(1), { "QueueTree.mk" => ctor }] }
      child = parent.add_decl_core(:inductive, families: group)
      next "PARAM occupied #{label} ok" if occupied
      nested = child.constant_info("QueueTree").details[:nested]
      main = child.constant_info("QueueTree.rec").details
      order = (1..3).flat_map do |i|
        aux = child.find_constant("QueueTree.rec_#{i}")
        aux ? aux.details[:rules].map { |rule| rule[:constructor] } : []
      end
      "PARAM queue #{label} #{nested} #{main[:motives]} #{main[:minors]} #{order.join(' ')}"
    rescue MiniLean::Error => e
      raise unless occupied && e.kind == :alreadyDeclared
      env, name = e.kernel_arguments
      names = %w[QueueTree QueueTree.mk QueueTree.rec QueueTree.rec_1 QueueTree.rec_2 QueueTree.rec_3
                 _nested.ProbeBox_1 _nested.ProbeBox_1.mk _nested.List_2 _nested.List_2.rec
                 _nested.ProbePhantom_2 _nested.List_3.rec]
      kinds = names.map { |key| env.find_constant(key)&.kind || "-" }
      "PARAM occupied #{label} #{name} #{kinds.join(' ')}"
    end
  end

  def container_cases
    parent = MiniLean::Prelude.new
    tree = const("BranchTree")
    n = const("Nat")
    first = pi(n, tree, name: "i")
    variants = {
      same: first, rename: pi(n, tree, name: "j"), implicit: pi(n, tree, name: "i", info: :implicit),
      beta: pi(n, app(lam(sort(1), var(0)), tree), name: "x"), different: pi(const("Bool"), tree, name: "x")
    }
    variants.map do |label, second|
      list = const("List", 0)
      ctor = pi(app(list, first), pi(app(list, second), tree))
      group = { "BranchTree" => [sort(1), { "BranchTree.mk" => ctor }] }
      child = parent.add_decl_core(:inductive, families: group)
      family = child.constant_info("BranchTree").details
      rec = child.constant_info("BranchTree.rec").details
      extra = child.contains_constant?("BranchTree.rec_2")
      body = child.constant_info("BranchTree.rec").type
      rec[:motives].times { body = body[2] }
      describe = lambda do |signature|
        element = signature[2][1][2]
        "#{element[3]}/#{element[4] == 'implicit'}"
      end
      fields = [child.constant_info("BranchTree.mk").type, body[1]].map(&describe)
      "PARAM containers #{label} #{family[:nested]} #{rec[:motives]} #{rec[:minors]} #{extra} #{fields.join(' ')}"
    end
  end

  def compare
    require "open3"
    require "tempfile"
    out, status = Tempfile.create(["parameters", ".lean"]) do |script|
      source = File.read(File.join(__dir__, "Parameters.lean"), encoding: "UTF-8")
      export = File.read(File.join(__dir__, "Export.lean"), encoding: "UTF-8")
      script.write(source.sub("open Lean") { export })
      script.flush
      Open3.capture2e("lean", script.path)
    end
    abort out unless status.success?
    results = out.lines.grep(/^PARAM /).map(&:strip)
    expected = [false, true].product([false, true]).map do |domain, argument|
      "PARAM #{domain} #{argument} #{accepts?(domain, argument)}"
    end
    [false, true].each { |d| expected << "PARAM mutual #{d} #{mutual?(d)}" }
    expected.concat(mutual_level_names)
    expected.concat(header_cases)
    expected.concat(nested_header_cases)
    expected.concat(invalid_cases)
    expected.concat(priority_cases)
    expected.concat(early_cases)
    expected.concat(snapshot_cases)
    expected.concat(index_box_cases)
    expected.concat(hypothesis_cases)
    expected.concat(root_cases)
    expected << scoped_family
    expected << nested_universe_error
    expected.concat(queue_cases)
    expected.concat(queue_cases(occupied: true))
    begin
      register_nested_index(var(0))
    rescue MiniLean::Error => e
      raise unless e.kind == :other
      expected << "PARAM nestedError local #{e.message}"
    end
    expected.concat(container_cases)
    expected.concat(field_cases)
    [%i[u], %i[u u_1], %i[result], %i[succ max imax], %i[u u]].each do |params|
      expected << "PARAM fresh #{params.join(',')} #{fresh_level(params)}"
      names = fresh_levels(params)
      expected << "PARAM freshLevels #{params.join(',')} #{names.is_a?(Array) ? names.join(',') : names}"
    end
    expected.concat(evidence_cases)
    { prop: 0, type: 1, variable: :w, maxOne: [:max, :w, 1], imaxLeft: [:imax, 1, :w],
      imaxRight: [:imax, :w, 1], imaxZero: [:imax, :w, [:max, 0, 0]] }.each do |label, level|
      expected << "PARAM elimination #{label} #{elimination_arity(level)}"
      info = single_recursor(level)
      expected << "PARAM single #{label} #{info.levels.length} #{info.details[:k]}"
    end
    expected << "PARAM sibling #{sibling_visible?}"
    expected << "PARAM nestedIndex fixed #{nested_index?(nat(0))}"
    expected << "PARAM nestedIndex local #{nested_index?(var(0))}"
    names = %w[_nested _nested.X _nestedX Outer._nested.X «_nested».X «_nested.X» _nested.3 «_nested».«a.b»]
    names.product(%i[header field]).each do |name, label|
      expected << "PARAM reserved #{name} #{label} #{reserved?(name, label)}"
    end
    %i[same other beta].product([false, true]).each do |label, flag|
      expected << "PARAM hidden #{label} #{flag} #{hidden?(label, flag)}"
    end
    %i[head tail ctor].product([0, 1]).each do |label, params|
      expected << "PARAM wrapped #{label} #{params} #{wrapped?(label, params)}"
    end
    abort "Lean: #{results.inspect}\nRuby: #{expected.inspect}" unless results.sort == expected.sort
    puts results
  end
end

ParameterProbe.compare if $PROGRAM_NAME == __FILE__
