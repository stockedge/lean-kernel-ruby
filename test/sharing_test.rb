# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/module_replay"
require "tempfile"

class SharingTest < Minitest::Test
  include MiniLean::Terms

  def test_kernel_results_do_not_expose_the_registered_type_or_body
    k = MiniLean::Checker.new
    k.declare("A", sort(1))
    a = const("A")
    k.declare("idA", pi(a, a), lam(a, var(0)))
    branch = k.dup
    id = const("idA")
    branch.kernel_check(id)[1].clear
    branch.kernel_whnf(id)[2].clear
    assert_equal const("A"), a
    assert_equal pi(a, a), k.kernel_check(id)
    assert_equal lam(a, var(0)), k.kernel_whnf(id)

    error = assert_raises(MiniLean::Error) { branch.kernel_check(app(id, a)) }
    assert_equal :appTypeMismatch, error.kind
    error.details.fetch(:fun_type).clear
    assert_equal pi(a, a), k.kernel_check(id)
  end

  def test_declaration_inputs_cannot_rewrite_a_checked_environment
    base = MiniLean::Checker.new(lean_nat: true)
    base.polymorphic("Nat", [], sort(1))
    %i[add_decl_core add_decl_without_checking].each do |operation|
      name = +"answer"
      type = const(+"Nat")
      body = nat(7)
      branch = base.public_send(operation, :definition, name: name, type: type, value: body)
      child = branch.add_decl_core(:axiom, name: "P", type: sort(0))
      name.replace("changed")
      type[1].replace("Bool")
      body.replace(sort(1))

      [branch, child].each do |env|
        assert_equal const("Nat"), env.infer(const("answer"))
        assert_equal nat(7), env.whnf(const("answer"))
        refute env.contains_constant?("changed")
      end
      refute base.contains_constant?("answer")
    end
  end

  def test_registration_preserves_shared_subterms_and_detaches_query_results
    k = MiniLean::Checker.new
    shared = sort(1)
    env = k.add_decl_core(:axiom, name: "F", type: pi(shared, shared))
    shared.clear
    result = env.find_constant("F").type
    assert_same result[1], result[2]
    result[1].clear
    assert_equal pi(sort(1), sort(1)), env.find_constant("F").type
  end

  def test_arguments_after_the_major_premise_reach_the_selected_branch
    k = MiniLean::Checker.new(lean_nat: true)
    bit = const("Bit")
    off, on = const("off"), const("on")
    k.inductive({ "Bit" => [sort(1), { "off" => bit, "on" => bit }] })
    motive = lam(bit, pi(bit, pi(bit, bit)))
    first = lam(bit, lam(bit, var(1)))
    last = lam(bit, lam(bit, var(0)))
    choose = app(const("Bit.rec", 1), motive, first, last)
    assert_equal bit, k.infer(app(choose, off, off, on))
    assert_equal off, k.whnf(app(choose, off, off, on))
    assert_equal on, k.whnf(app(choose, on, off, on))
    stuck = app(choose, var(0), off, on)
    assert_equal stuck, k.whnf(stuck, [bit])
  end

  def test_unfolded_bodies_are_shared_only_for_the_same_universe_arguments
    k = MiniLean::Checker.new
    k.polymorphic("identity", [:u], pi(sort(:u), pi(var(0), var(1))),
                  lam(sort(:u), lam(var(0), var(0))))
    lookup = ->(level) { k.send(:lookup, const("identity", level), body: true) }
    first = k.send(:with_comparisons) do
      body = lookup.call(1)
      assert_same body, lookup.call(1)
      assert_equal lam(sort(2), lam(var(0), var(0))), lookup.call(2)
      assert_equal sort(1), body[1]
      body
    end
    k.send(:with_comparisons) { refute_same first, lookup.call(1) }
  end

  def test_shift_reuses_only_sufficiently_deep_bindings
    k = MiniLean::Checker.new
    open_term = app(const("f"), var(0))
    closed = lam(const("Nat"), open_term)
    k.send(:with_comparisons) do |cache|
      assert_same closed, k.shift(closed, 2)
      assert cache.closed_at?(closed, 0)
      assert cache.closed_at?(open_term, 1)
      refute cache.closed_at?(open_term, 0)
      assert_equal app(const("f"), var(2)), k.shift(open_term, 2)
      assert_equal app(const("f"), nat(3)), k.substitute(open_term, nat(3))
    end
  end

  def test_identity_substitution_does_not_prove_closedness
    k = MiniLean::Checker.new
    x = var(0)
    term = app(const("f"), x)
    k.send(:with_comparisons) do |cache|
      assert_same term, k.substitute(term, x)
      assert_same term, k.shift(term, 0)
      refute cache.closed_at?(term, 0)
      assert_equal app(const("f"), var(1)), k.shift(term, 1)
    end
  end

  def test_only_variables_in_scope_count_as_locals
    index = MiniLean::TermIndex.new
    n = const("Nat")
    refute index.has_local?(var(0), 0)
    assert index.has_local?(["fvar", :x], 0)
    refute index.has_local?(lam(n, app(var(0), var(2))), 1)
    assert index.has_local?(lam(n, app(var(1), var(2))), 1)
    # 同じ部分式でも、束縛の内側では番号の指す先が異なる。
    shared = app(var(0), var(3))
    assert index.has_local?(app(shared, lam(n, shared)), 1)
    refute index.has_local?(bind(n, var(2), shared), 1)
  end

  def test_local_variables_for_eager_reduction
    index = MiniLean::TermIndex.new
    n = const("Nat")
    assert index.has_local?(var(0))
    refute index.has_local?(lam(n, var(0)))
    assert index.has_local?(lam(n, var(1)))
    assert index.has_local?(lam(n, app(["fvar", :f], var(0))))
    refute index.has_local?(bind(n, nat(0), var(0)))
  end

  def test_equal_independently_built_shared_terms
    k = MiniLean::Checker.new
    n = k.declare("Nat", sort(1))
    f = k.declare("f", pi(n, pi(n, n)))
    build = ->(x) { 60.times.reduce(x) { |t, _| app(f, t, t) } }
    left = build.call(nat(0))
    right = build.call(nat(0))
    refute_same left, right
    assert k.equal_terms?(left, right)
    cache = MiniLean::ComparisonCache.new
    refute cache.same_syntax?(left, build.call(nat(1)))
  end

  def test_simultaneous_substitution_under_binders
    n = const("Nat")
    body = lam(n, app(var(3), var(2), var(1), var(0)))
    expected = lam(n, app(var(1), var(2), nat(7), var(0)))
    assert_equal expected, substitute_many(body, [var(1), nat(7)])
    assert_same body, substitute_many(body, [])
    (1..5).each do |count|
      args = Array.new(count) { |i| app(const("f"), var(i)) }
      term = bind(n, var(0), lam(n, app(const("g"), *(0..count + 3).map { |i| var(i) })))
      sequential = term
      args.each_index.reverse_each do |i|
        sequential = substitute(sequential, shift(args[i], i))
      end
      assert_equal sequential, substitute_many(term, args)
    end
  end

  def test_known_type_flushes_arguments_before_exposing_a_function
    k = MiniLean::Checker.new
    n = k.declare("Nat", sort(1))
    identity = lam(sort(1), lam(var(0), var(0)))
    # id (Nat → Nat) を適用して初めて、三つ目の引数を取る Π が現れる。
    call = app(identity, pi(n, n), lam(n, var(0)), nat(4))
    assert_equal n, k.infer(call)
    k.send(:with_comparisons) { assert_equal n, k.send(:known_type, call, []) }
    assert_equal nat(4), k.whnf(call)
  end

  def test_lazy_node_tables_compare_content_and_detect_replaced_exports
    Tempfile.create("module") do |file|
      rows = %w[A B].map do |source|
        [source, { "name" => "命題", "kind" => "theorem", "levels" => [],
                   "type" => ["ref", 0], "nodes" => [pi(sort(0), pi(var(0), var(1)))],
                   "body" => lam(sort(0), lam(var(0), var(0))), "deps" => [] }]
      end
      file.binmode
      rows.each { |row| file.write(JSON.generate(row) + "\r\n") }
      file.flush
      entries = ModuleReplay.merge_modules(ModuleNodes.read_rows(file.path))
      assert_equal 1, entries.size
      replay = ModuleReplay.new(entries)
      assert_equal ["checked"], replay.run.fetch("命題")

      file.truncate(0)
      result = ModuleReplay.new(entries).run.fetch("命題")
      assert_equal ["failed", "module export changed during replay"], result
      error = assert_raises(RuntimeError) { entries.first.fetch("nodes").each(&:first) }
      assert_match(/changed during replay/, error.message)
    end
  end

  def test_replay_shares_frozen_leaves_without_sharing_variable_types
    atoms = {}
    decode = lambda do |domain|
      nodes = [domain, var(0), ["lam", ["ref", 0], ["ref", 1]]]
      Signature.new("identity", ["ref", 2], [], nodes: nodes, atoms: atoms).type
    end
    name = +"Nat"
    first = decode.call(const(name))
    name.replace("Changed")
    second = decode.call(const("Nat"))
    third = decode.call(sort(1))
    assert_same first[1], second[1]
    assert_same first[2], third[2]
    assert_predicate first[1], :frozen?
    assert_predicate first[1][1], :frozen?
    assert_predicate first[1][2], :frozen?
    checker = MiniLean::Checker.new
    n = checker.declare("Nat", sort(1))
    checker.send(:with_comparisons) do
      assert_equal pi(n, n), checker.infer(first)
      assert_equal pi(sort(1), sort(1)), checker.infer(third)
    end
  end

  def test_metadata_keeps_duplicate_keys_and_typed_values
    name = { "num" => { "pre" => "anonymous", "i" => 42 } }
    data = [[name, { "ofInt" => { "v" => -3 } }], [name, { "ofNat" => { "v" => 2**80 } }]]
    nodes = [sort(1), ["mdata", data, ["ref", 0]]]
    term = Signature.new("tagged", ["ref", 1], [], nodes: JSON.parse(JSON.generate(nodes))).type
    assert_equal ["mdata", data, sort(1)], term
    assert_equal sort(2), MiniLean::Checker.new.kernel_check(term)
  end

  def test_backward_references_only
    nodes = [var(0), ["app", ["ref", 0], ["ref", 0]]]
    term = Signature.new("shared", ["ref", 1], [], nodes: nodes).type
    assert_same term[1], term[2]
    [-1, 0, 1].each do |index|
      assert_raises(RuntimeError) { Signature.new("bad", sort(0), [], nodes: [["ref", index]]) }
    end
  end

  def test_shape_numbers_survive_collection_and_do_not_alias_literals
    index = MiniLean::TermIndex.new
    child = nat(42)
    number = index.id(child)
    refute_equal index.id([child]), index.id([number])
    identity = lam(sort(1), var(0))
    expected = index.id(identity)
    3.times do
      GC.start
      assert_equal expected, index.id(identity)
      assert_equal expected, index.id(lam(sort(1), var(0)))
      assert index.closed_at?(identity, 0)
    end
  end

  def test_depth_matters_for_shared_variables
    x = var(0)
    term = app(x, lam(sort(0), x))
    assert_equal app(nat(3), lam(sort(0), x)), substitute(term, nat(3))
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) { checker.declare("open", term) }
    assert_match(/loose/, error.message)
  end

  def test_shared_tree_does_not_need_expansion
    tree = var(0)
    40.times { tree = app(tree, tree) }
    changed = substitute(tree, nat(2))
    assert_same changed[1], changed[2]
    index = MiniLean::TermIndex.new
    assert_equal index.id(changed), index.id(changed.dup)
    refute_equal index.id(tree), index.id(changed)
    deep = var(0)
    8000.times { deep = app(const("f"), deep) }
    assert_equal index.id(deep), index.id(deep.dup)
  end

  def test_term_index_uses_compact_exact_shape_keys
    index = MiniLean::TermIndex.new
    root = var(0)
    600.times { |i| root = app(root, const("shape#{i}")) }
    assert_equal index.id(root), index.id(root.dup)

    shapes = index.instance_variable_get(:@by_shape)
    assert_operator shapes.size, :>, MiniLean::TermIndex::PACKED_SHAPE_THRESHOLD
    assert shapes.keys.all? { |key| key.is_a?(String) && key.encoding == Encoding::BINARY && key.frozen? }

    refute_equal index.id(app(const("shape0"), var(0))), index.id(app(const("shape1"), var(0)))
  end

  def test_only_bodies_bind_variables
    index = MiniLean::TermIndex.new
    n = const("Nat")
    x = var(0)
    closed = [lam(n, x), pi(n, x), bind(n, nat(0), x), lam(n, lam(n, var(1)))]
    open_terms = [lam(x, x), pi(x, x), bind(n, x, x), bind(x, nat(0), x), lam(n, var(1))]
    closed.each do |term|
      assert_nil index.context_id([n], index.id(term))
      assert index.closed_at?(term, 0)
    end
    open_terms.each do |term|
      id = index.id(term)
      refute_equal index.context_id([n], id), index.context_id([sort(1)], id)
      refute index.closed_at?(term, 0)
      assert index.closed_at?(term, 1)
    end
  end

  def test_substitution_reuses_unchanged_branches_and_shifted_arguments
    n = const("Nat")
    closed = lam(n, var(0))
    body = lam(n, app(closed, var(1), var(1)))
    replacement = app(const("f"), var(0))
    result = substitute(body, replacement)
    assert_equal lam(n, app(closed, app(const("f"), var(1)), app(const("f"), var(1)))), result
    assert_same closed, result[2][1][1]
    assert_same result[2][1][2], result[2][2]
    assert_same closed, shift(closed, 1)
  end

  def test_indexed_substitution_still_replaces_external_variables
    k = MiniLean::Checker.new
    n = const("Nat")
    body = lam(n, app(var(1), var(0)))
    k.send(:with_comparisons) do |cache|
      cache.cached_type(body, [n])
      assert_equal lam(n, app(const("f"), var(0))), k.substitute(body, const("f"))
      assert_equal lam(n, app(var(3), var(0))), k.shift(body, 2)
    end
  end

  def test_distinct_proofs_are_checked_before_registration
    rows = [["A", "P", sort(0)], ["A", "p", const("P")], ["B", "q", const("P")]].map do |source, name, type|
      deps = name == "P" ? [] : ["P"]
      [source, { "kind" => "axiom", "name" => name, "type" => type, "deps" => deps, "levels" => [] }]
    end
    %w[p q].each do |proof|
      rows << [proof, { "kind" => "theorem", "name" => "t", "type" => const("P"),
                        "levels" => [], "body" => const(proof), "deps" => ["P", proof] }]
    end
    run = -> { ModuleReplay.new(ModuleReplay.merge_modules(rows)).run(roots: ["t"]) }
    assert_equal ["checked"], run.call.fetch("t")
    rows.last.last["body"] = sort(0)
    assert_equal "failed", run.call.fetch("t").first
    rows.last.last["type"] = sort(1)
    assert_raises(RuntimeError) { run.call }
  end
end
