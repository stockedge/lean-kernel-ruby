# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module NestedNamesProbe
  extend MiniLean::Terms
  module_function

  def register(name, ctor, mode = :normal)
    env = MiniLean::Checker.new
    u = sort(1)
    env.declare("Nat", u)
    mk = pi(u, pi(var(0), app(const(name), var(1))))
    env.inductive({ name => [pi(u, u), { ctor => mk }] }, parameters: 1)
    env.declare("_nested.BagTest_1.«_@».Demo._hyg.42.mk", u) if mode == :collision
    tree = const("NameTree")
    arg = mode == :negative ? pi(tree, const("Nat")) : tree
    node = pi(app(const(name), arg), tree)
    env.add_decl_core(:inductive, families: { "NameTree" => [u, { "NameTree.mk" => node }] })
  end

  def snapshot(env)
    u = sort(1)
    tree = const("SnapTree")
    child = app(const("List", 0), app(tree, var(0)))
    body = pi(child, app(tree, var(1)))
    cases = { "SnapTree.node" => pi(u, body, name: "first", info: :implicit),
              "SnapTree.later" => pi(u, body, name: "later"),
              "SnapTree.bad" => pi(u, const("MissingSnap")) }
    env.inductive({ "SnapTree" => [pi(u, u, name: "x"), cases] }, parameters: 1)
    raise "expected unknown constant"
  rescue MiniLean::Error => error
    raise unless error.kind == :unknownConstant && error.details[:name] == "MissingSnap"
    error.environment
  end

  def snapshot_rows
    env = snapshot(MiniLean::Prelude.new)
    %w[SnapTree _nested.List_1].map do |name|
      info = env.constant_info(name)
      details = info.details
      group = details.fetch(:all).join(", ")
      constructors = details.fetch(:constructors).join(", ")
      ["NESTNAME snapshot", name, info.type[3], info.type[4] == "implicit",
       details.fetch(:nested), details.fetch(:recursive), "[#{group}]", "[#{constructors}]"].join(" ")
    end
  end

  def flag_rows
    base = MiniLean::Prelude.new
    busy = base.dup
    busy.declare("FlagTree.rec_1", sort(1))
    tree = const("FlagTree")
    { plain: tree, function: pi(const("Nat"), tree) }.flat_map do |label, element|
      node = pi(app(const("List", 0), element), tree)
      families = { "FlagTree" => [sort(1), { "FlagTree.node" => node }] }
      child = base.add_decl_core(:inductive, families: families)
      begin
        busy.add_decl_core(:inductive, families: families)
        raise "expected collision"
      rescue MiniLean::Error => error
        raise unless error.kind == :alreadyDeclared && error.details[:name] == "FlagTree.rec_1"
        snapshot = error.environment
      end
      { ok: child, collision: snapshot }.map do |stage, env|
        info = env.constant_info("FlagTree").details
        "NESTNAME flags #{label} #{stage} #{info.fetch(:recursive)} #{info.fetch(:reflexive)}"
      end
    end
  end

  def rows
    cases = { simple: "BagTest.mk", external: "makeBag", dotted: "«Bag.Test».mk", root: "UniqueMK", similar: "BagTestX.mk",
              deep: "BagTest.More.mk", quoted: "«BagTest.mk»", number: "BagTest.3.mk" }
    parents = { number: "BagTest.3", dotted: "«Bag.Test»", root: "[anonymous]" }
    parents[:scoped] = "BagTest._@.Demo._hyg.42"
    cases[:scoped] = "BagTest.«_@».Demo._hyg.42.mk"
    trials = cases.to_a.product(%i[normal negative])
    trials << [[:scoped, cases[:scoped]], :collision]
    trials.map do |(label, ctor), mode|
      name = parents.fetch(label, "BagTest")
      prefix = "NESTNAME #{label} #{mode}"
      begin
        env = register(name, ctor, mode)
        rule = env.constant_info("NameTree.rec_1").details.fetch(:rules).first
        raise "wrong restored constructor" unless rule.fetch(:constructor) == ctor
        "#{prefix} ok"
      rescue MiniLean::Error => error
        detail = error.kind == :alreadyDeclared ? "duplicate #{error.details.fetch(:name)}" : error.message
        "#{prefix} #{detail}"
      end
    end
  end

  def reuse_rows
    env = MiniLean::Prelude.new
    u = sort(1)
    env.declare("SnapBox.rec_1", u)
    box = const("SnapBox")
    children = app(const("List", 0), app(box, var(0)))
    node = pi(u, pi(children, app(box, var(1))))
    tree = const("NextTree")
    families = { "NextTree" => [u, { "NextTree.node" => pi(app(box, tree), tree) }] }
    rows = { early: pi(u, const("MissingResult")), late: node }.flat_map do |stage, body|
      snapshot = box_snapshot(env, body, stage)
      begin
        child = snapshot.add_decl_core(:inductive, families: families)
        result = "ok #{child.constant_info('NextTree').details.fetch(:nested)}"
      rescue MiniLean::Error => error
        raise unless error.kind == :unknownConstant
        result = "missing #{error.details.fetch(:name)}"
      end
      raise "changed input" if snapshot.contains_constant?("NextTree") || env.contains_constant?("SnapBox")
      subject = app(box, const("Nat"))
      extended = snapshot.add_decl_core(:axiom, name: "sampleBox", type: subject)
      projection = projection_result(stage) do
        extended.add_decl_core(:definition, name: "getChildren", type: app(const("List", 0), subject),
                               value: proj("SnapBox", 0, const("sampleBox")), hint: :opaque)
      end
      ["NESTNAME reuse #{stage} #{result}", projection]
    end
    rows << projection_result(:self) do
      self_type = const("SelfBox")
      ctor = pi(self_type, pi(proj("SelfBox", 0, var(0)), self_type))
      env.add_decl_core(:inductive, families: { "SelfBox" => [u, { "SelfBox.mk" => ctor }] })
    end
  end

  def projection_result(stage)
    yield
    "NESTNAME projection #{stage} ok"
  rescue MiniLean::Error => error
    raise unless error.kind == :unknownConstant
    "NESTNAME projection #{stage} missing #{error.details.fetch(:name)}"
  end

  def box_snapshot(env, body, stage)
    box = { "SnapBox" => [pi(sort(1), sort(1)), { "SnapBox.node" => body }] }
    env.add_decl_core(:inductive, families: box, parameters: 1)
    raise "expected failure"
  rescue MiniLean::Error => error
    expected = stage == :early ? :unknownConstant : :alreadyDeclared
    raise unless error.kind == expected
    error.environment
  end

  def eta_snapshot(mode)
    u = sort(1)
    box = const("EtaBox")
    ctor = %i[field eta].include?(mode) ? pi(const("Nat"), box) : box
    last = mode == :early ? const("MissingResult") : const("EtaOther")
    group = { "EtaBox" => [u, { "EtaBox.mk" => ctor }],
              "EtaOther" => [u, { "EtaBox.mk" => last }] }
    MiniLean::Prelude.new.add_decl_core(:inductive, families: group)
    raise "expected partial group"
  rescue MiniLean::Error => error
    expected = mode == :early ? :unknownConstant : :alreadyDeclared
    raise unless error.kind == expected
    error.environment
  end

  # v : P x を P y の値として登録し、宣言検査から x と y の比較を呼び出す。
  def eta_rows
    %i[early unit field eta].map do |mode|
      env = eta_snapshot(mode)
      box = const("EtaBox")
      x = const("etaX")
      y = mode == :eta ? app(const("EtaBox.mk"), proj("EtaBox", 0, x)) : const("etaY")
      p = const("etaP")
      { "etaX" => box, "etaY" => box, "etaP" => pi(box, sort(1)), "etaV" => app(p, x) }.each do |name, type|
        env = env.add_decl_core(:axiom, name: name, type: type)
      end
      result = eta_result(env, app(p, y))
      "NESTNAME eta #{mode} #{result}"
    end
  end

  def eta_result(env, type)
    env.add_decl_core(:definition, name: "etaW", type: type, value: const("etaV"), hint: :opaque)
    "ok"
  rescue MiniLean::Error => error
    return "missing #{error.details.fetch(:name)}" if error.kind == :unknownConstant
    raise unless error.kind == :declTypeMismatch
    "mismatch"
  end

  def level_rows
    env = MiniLean::Prelude.new
    t = sort(1)
    tree = const("NLTree")
    levels = { good: [0], missing: [], extra: [0, 1], unknown: [:v] }
    %w[List GhostBag UnsafeBag].flat_map do |name|
      unless name == "List"
        env.inductive({ name => [pi(t, t), {}] }, parameters: 1, levels: [:u], unsafe: name == "UnsafeBag")
      end
      levels.flat_map do |label, us|
        { plain: tree, negative: pi(tree, tree) }.map do |mode, arg|
          node = pi(app(const(name, *us), arg), tree)
          result = begin
            env.add_decl_core(:inductive, families: { "NLTree" => [t, { "NLTree.node" => node }] })
            "ok"
          rescue MiniLean::Error => error
            raise unless error.kind == :other
            error.message
          end
          "NESTNAME levels #{name} #{label} #{mode} #{result}"
        end
      end
    end
  end

  def order_rows
    k = MiniLean::Checker.new
    t = sort(1)
    tree = const("OrderTree")
    bags = %w[BagA BagB «箱» LongContainer NS.Bag]
    bags.each { |name| k.inductive({ name => [pi(t, t), {}] }, parameters: 1) }
    field = ->(bag, missing) { app(const(bag), app(const(missing), tree)) }
    bags.product(bags).map do |a, b|
      node = pi(field.call(a, "AbsentA"), pi(field.call(b, "AbsentB"), tree))
      k.add_decl_core(:inductive, families: { "OrderTree" => [t, { "OrderTree.node" => node }] })
      raise "accepted missing constants"
    rescue MiniLean::Error => error
      raise unless error.kind == :unknownConstant
      "NESTNAME order #{a} #{b} #{error.details.fetch(:name)}"
    end
  end

  def hash_rows
    %w[[anonymous] _nested.BagA_1 _nested.BagA_2 A.3 A.18446744073709551616 «12345678» «箱»].map do |name|
      "NESTNAME hash #{name} #{MiniLean::NameOrder.hash64(name)}"
    end
  end

  def diagnostic_rows
    k = MiniLean::Prelude.new
    t = sort(1)
    tree = const("DiagTree")
    induct = ->(*ctors) { [:inductive, { families: { "DiagTree" => [t, ctors] } }] }
    %w[«a.b» «» «42» «~#a%BBb» «~#~#%25BB» 箱].flat_map do |part|
      name = "Diag.#{part}"
      ctor = [name, tree]
      cases = {
        duplicate: induct.call(ctor, ctor),
        return: induct.call([name, const("Nat")]),
        large: induct.call([name, pi(t, tree)]),
        reserved: induct.call([name, const("_nested.X")]),
        level: [:axiom, { name: "DiagA", type: sort(name.to_sym) }],
        repeat: [:axiom, { name: "DiagA", type: t, levels: [name.to_sym] * 2 }]
      }
      cases.map do |label, (kind, data)|
        k.add_decl_core(kind, **data)
        raise "accepted #{label} #{name}"
      rescue MiniLean::Error => error
        raise unless error.kind == :other
        "NESTNAME diagnostic #{label} #{error.message}"
      end
    end
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "NestedNames.lean"))
    abort output unless status.success?
    expected = output.lines.grep(/^NESTNAME /).map(&:strip)
    actual = rows + snapshot_rows + flag_rows + reuse_rows + eta_rows +
             level_rows + order_rows + hash_rows + diagnostic_rows
    abort "Lean #{expected} Ruby #{actual}" unless expected == actual
    puts actual
  end
end

NestedNamesProbe.compare if $PROGRAM_NAME == __FILE__
