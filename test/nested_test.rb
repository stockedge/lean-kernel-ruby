# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/nested_names_probe"

class NestedTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_kernel_display_does_not_merge_declaration_names
    quoted = "Diag.«a.b»"
    path = "Diag.a.b"
    assert_equal path, MiniLean::Names.kernel_display(quoted)
    assert_equal "Diag.«»", MiniLean::Names.kernel_display("Diag.«»")
    assert_equal "Diag.a»b", MiniLean::Names.kernel_display("Diag.«~#a%BBb»")
    env = @k.add_decl_core(:axiom, name: quoted, type: sort(1))
    env = env.add_decl_core(:axiom, name: path, type: @n)
    assert_equal sort(1), env.kernel_check(const(quoted))
    assert_equal @n, env.kernel_check(const(path))
    error = assert_raises(MiniLean::Error) { env.kernel_check(const(quoted, 0)) }
    assert_equal "incorrect number of universe levels parameters for 'Diag.a.b', #0 expected, #1 provided", error.message
  end

  def test_restored_arguments_are_checked_in_auxiliary_name_order
    rows = NestedNamesProbe.order_rows
    assert_equal 25, rows.size
    assert_includes rows, "NESTNAME order BagA BagA AbsentB"
    assert_includes rows, "NESTNAME order BagA BagB AbsentA"
    assert_includes rows, "NESTNAME order «箱» NS.Bag AbsentB"
  end

  def test_quick_order_breaks_hash_ties_by_name
    small = "A.17"
    large = "A.18446744073709551616"
    order = MiniLean::NameOrder
    assert_equal order.hash64(small), order.hash64(large)
    assert_equal [small, large], [large, small].sort_by { |name| order.key(name) }
    assert_equal 6_508_530_382_021_851_746, order.hash64("«箱»")
  end

  def test_nested_universe_checks_run_in_the_right_environment
    rows = NestedNamesProbe.level_rows
    assert_equal 24, rows.size
    assert_equal 3, rows.count { |row| row.end_with?(" ok") }
    assert_includes rows, "NESTNAME levels List missing plain invalid reference to undefined universe level parameter 'u'"
    assert_includes rows, "NESTNAME levels List extra plain invalid return type for '_nested.List_1.nil'"
    assert_includes rows, "NESTNAME levels GhostBag missing plain incorrect number of universe levels parameters for 'GhostBag', #1 expected, #0 provided"
    assert_includes rows, "NESTNAME levels UnsafeBag good plain invalid declaration, it uses unsafe declaration 'UnsafeBag'"
  end

  def test_failed_final_check_removes_the_restored_family_and_recursors
    t = sort(1)
    @k.inductive({ "GhostBag" => [pi(t, t), {}] }, parameters: 1, levels: [:u])
    tree = const("NLTree")
    register = lambda do |*levels|
      node = pi(app(const("GhostBag", *levels), tree), tree)
      @k.inductive({ "NLTree" => [t, { "NLTree.node" => node }] })
    end
    error = assert_raises(MiniLean::Error) { register.call }
    assert_match(/incorrect number of universe/, error.message)
    %w[NLTree NLTree.node NLTree.rec NLTree.rec_1 _nested.GhostBag_1].each do |name|
      refute @k.find_constant(name)
    end
    register.call(0)
    assert @k.find_constant("NLTree.rec_1")
  end

  def test_function_inside_list_is_reflexive_even_when_publication_fails
    assert_equal [
      "NESTNAME flags plain ok true false",
      "NESTNAME flags plain collision true false",
      "NESTNAME flags function ok true true",
      "NESTNAME flags function collision true true"
    ], NestedNamesProbe.flag_rows
  end

  def test_structure_equality_depends_on_constructor_registration
    assert_equal [
      "NESTNAME eta early missing EtaBox.mk",
      "NESTNAME eta unit ok",
      "NESTNAME eta field mismatch",
      "NESTNAME eta eta ok"
    ], NestedNamesProbe.eta_rows
  end

  def test_exception_environment_reuses_the_registered_container_header
    assert_equal [
      "NESTNAME reuse early missing SnapBox.node",
      "NESTNAME projection early missing SnapBox.node",
      "NESTNAME reuse late ok 2",
      "NESTNAME projection late ok",
      "NESTNAME projection self missing SelfBox.mk"
    ], NestedNamesProbe.reuse_rows
  end

  def test_first_public_recursor_collision_keeps_only_restored_declarations
    @k.declare("_nested.List_1", sort(1))
    @k.declare("Forest.rec_1", sort(1))
    tree = const("Forest")
    node = pi(app(const("List", 0), tree), tree)
    error = assert_raises(MiniLean::Error) do
      @k.nested_inductive("Forest", sort(1), { "Forest.node" => node })
    end
    assert_equal :alreadyDeclared, error.kind
    snapshot, name = error.kernel_arguments
    assert_equal "Forest.rec_1", name
    assert_equal node, snapshot.constant_info("Forest.node").type
    assert_equal :recursor, snapshot.constant_info("Forest.rec").kind
    assert_equal :axiom, snapshot.constant_info(name).kind
    assert_equal :axiom, snapshot.constant_info("_nested.List_1").kind
    %w[_nested.List_2 _nested.List_2.nil _nested.List_2.cons _nested.List_2.rec].each do |temporary|
      refute snapshot.contains_constant?(temporary)
    end
    refute @k.contains_constant?("Forest")
  end

  def test_failed_nested_group_exposes_auxiliary_binders_only_in_the_exception
    snapshot = NestedNamesProbe.snapshot(@k)
    aux = snapshot.constant_info("_nested.List_1")
    assert_equal :inductive, aux.kind
    assert_equal %w[first implicit], aux.type.drop(3)
    assert_equal %w[SnapTree _nested.List_1], snapshot.constant_info("SnapTree").details[:all]
    assert_equal %w[_nested.List_1.nil _nested.List_1.cons], aux.details[:constructors]
    %w[SnapTree _nested.List_1].each do |name|
      assert_raises(MiniLean::Error) { @k.constant_info(name) }
    end
  end

  def test_indexed_nested_recursor_passes_the_index_to_the_motive
    box = const("Box")
    zero = const("Nat.zero")
    pack = pi(sort(1), pi(var(0), app(box, var(1), zero)), info: :implicit)
    @k.inductive({ "Box" => [pi(sort(1), pi(@n, sort(1))), { "Box.pack" => pack }] }, parameters: 1)

    tree = const("Tree")
    boxes = app(box, tree)
    node = pi(@n, pi(app(boxes, var(0)), tree))
    @k.nested_inductive("Tree", sort(1), { "leaf" => tree, "node" => node })
    packed = app(const("Box.pack"), tree, const("leaf"))
    value = app(const("node"), zero, packed)

    # node は箱の帰納法の仮定を返し、pack は中の木の結果に 1 を足す。
    motive = lam(@n, lam(app(boxes, var(0)), @n))
    on_node = lam(@n, lam(app(boxes, var(0)), lam(@n, var(0))))
    on_pack = lam(tree, lam(@n, app(const("Nat.succ"), var(0))))
    result = app(const("Tree.rec", 1), lam(tree, @n), motive, nat(8), on_node, on_pack, value)
    assert @k.check(result, @n)
    assert_equal nat(9), @k.whnf(result)
    assert_raises(MiniLean::Error) { @k.infer(app(const("node"), nat(1), packed)) }
  end

  def test_expansion_leaves_the_index_of_a_nested_type_untouched
    tree = const("IndexTree")
    list = app(const("List", 0), tree)
    box = app(const("IndexBox"), tree)
    # 別のフィールドで List IndexTree が補助型になっても、この添字には入らない。
    replacements = { list => const("AuxList"), box => const("AuxBox") }
    signature = pi(list, pi(app(box, list), tree))
    expected = pi(const("AuxList"), pi(app(const("AuxBox"), list), tree))
    assert_equal expected, @k.send(:replace_containers, signature, replacements, [])
  end

  def test_restoration_uses_outer_parameter_and_keeps_remaining_arguments
    templates = { "Aux" => [app(const("Row"), var(0)), "type"] }
    term = pi(sort(1), pi(@n, app(const("Aux"), var(0), var(0))), name: "A")
    expected = pi(sort(1), pi(@n, app(const("Row"), var(1), var(0))), name: "A")
    assert_equal expected, @k.send(:restore_nested_term, term, 1, templates, {})
  end

  def test_restoration_rejects_missing_binders_and_arguments
    error = assert_raises(MiniLean::Error) { @k.send(:restore_nested_term, @n, 1, {}, {}) }
    assert_match(/fewer binders than parameters/, error.message)
    %w[type constructor].each do |kind|
      templates = { "Aux" => [var(0), kind] }
      error = assert_raises(MiniLean::Error) do
        @k.send(:restore_nested_term, lam(sort(1), const("Aux")), 1, templates, {})
      end
      assert_includes error.message, "auxiliary #{kind} is not applied to all parameters"
    end
  end

  def test_nested_constructor_must_have_the_container_prefix
    %w[makeBag BagTestX.mk «BagTest.mk»].each do |ctor|
      error = assert_raises(MiniLean::Error) { NestedNamesProbe.register("BagTest", ctor) }
      assert_equal :alreadyDeclared, error.kind
      assert_equal ctor, error.details.fetch(:name)
    end
  end

  def test_scoped_auxiliary_constructor_collides_before_restoration
    name = "BagTest._@.Demo._hyg.42"
    ctor = "BagTest.«_@».Demo._hyg.42.mk"
    error = assert_raises(MiniLean::Error) { NestedNamesProbe.register(name, ctor, :collision) }
    assert_equal :alreadyDeclared, error.kind
    assert_equal "_nested.BagTest_1.«_@».Demo._hyg.42.mk", error.details.fetch(:name)
  end

  def test_nested_name_numbers_and_quoted_components
    assert_equal "_nested._1", MiniLean::Names.nested_auxiliary("«»", 1)
    assert_equal "_nested.Box_2._@.Demo._hyg.42.43",
                 MiniLean::Names.nested_auxiliary("Box._@.Demo._hyg.42.43", 2)
    assert_equal "_nested.BagTest.3._1", MiniLean::Names.nested_auxiliary("BagTest.3", 1)
    assert_equal "_nested.«Bag.Test_2»", MiniLean::Names.nested_auxiliary("«Bag.Test»", 2)
    assert_equal "_nested_1", MiniLean::Names.nested_auxiliary("[anonymous]", 1)
    assert_equal "New.More.mk", MiniLean::Names.replace_prefix("Bag.More.mk", "Bag", "New")
    assert_equal "Bag.«3».mk", MiniLean::Names.replace_prefix("Bag.«3».mk", "Bag.3", "New")
  end

  def test_nested_budget_boundary_and_temporary_names
    tree = const("CostTree")
    children = app(const("List", 0), tree)
    families = { "CostTree" => [sort(1), { "CostTree.mk" => pi(children, tree) }] }
    before = @k.constant_names
    assert_raises(MiniLean::HeartbeatExceeded) do
      @k.with_limits(max_heartbeats: 490) { @k.inductive(families) }
    end
    assert_equal before, @k.constant_names
    @k.with_limits(max_heartbeats: 491) { @k.inductive(families) }
    assert_equal %w[CostTree CostTree.mk CostTree.rec CostTree.rec_1], (@k.constant_names - before).sort
    assert_equal pi(children, tree), @k.constant_info("CostTree.mk").type
    rules = @k.constant_info("CostTree.rec_1").details.fetch(:rules)
    assert_equal %w[List.nil List.cons], rules.map { |rule| rule.fetch(:constructor) }
    rules.each { |rule| refute_includes rule.fetch(:rhs).flatten, "_nested.List_1" }
  end

  def test_two_lists_of_functions_share_the_same_induction_hypothesis_type
    tree = const("BranchTree")
    fn = pi(@n, tree, name: "i")
    list = const("List", 0)
    first = app(list, fn)
    second = app(list, pi(@n, tree, name: "j", info: :implicit))
    ctor = pi(first, pi(second, tree))
    @k.inductive({ "BranchTree" => [sort(1), { "BranchTree.mk" => ctor }] })

    empty = app(const("List.nil", 0), fn)
    value = app(const("BranchTree.mk"), empty, empty)
    # 二つ目のリストに対する帰納法の仮定を返す。
    node = lam(first, lam(second, lam(@n, lam(@n, var(0)))))
    cons = lam(fn, lam(first, lam(pi(@n, @n), lam(@n, var(0)))))
    result = app(const("BranchTree.rec", 1), lam(tree, @n), lam(first, @n), node, nat(7), cons, value)
    assert @k.check(result, @n)
    assert_equal nat(7), @k.whnf(result)
    refute @k.contains_constant?("BranchTree.rec_2")
  end

  def test_nested_binders_keep_both_outer_parameters
    tree = const("Pairs")
    list = const("List", 0)
    header = pi(sort(1), pi(sort(1), sort(1)))
    # α, β の内側で前のフィールドを一つ越えると、両方の番号が 1 増える。
    field = lambda do |offset, name|
      result = app(tree, var(offset + 2), var(offset + 1))
      app(list, pi(var(offset + 1), result, name: name))
    end
    signature = lambda do |name|
      fields = pi(field.call(0, "i"), pi(field.call(1, name), app(tree, var(3), var(2))))
      pi(sort(1), pi(sort(1), fields))
    end
    @k.inductive({ "Pairs" => [header, { "Pairs.mk" => signature.call("j") }] }, parameters: 2)
    assert_equal signature.call("i"), @k.constant_info("Pairs.mk").type
    assert_equal 1, @k.constant_info("Pairs").details[:nested]
  end

  def test_nested_list
    list = const("Chain")
    empty = forall(sort(1)) { |a| app(list, a) }
    cons = forall(sort(1)) { |a| pi(a, pi(app(list, a), app(list, a))) }
    @k.inductive({ "Chain" => [pi(sort(1), sort(1)), { "Chain.nil" => empty, "Chain.cons" => cons }] },
                 parameters: 1)
    tree = const("Tree")
    trees = app(list, tree)
    @k.nested_inductive("Tree", sort(1), { "leaf" => tree, "node" => pi(trees, tree) },
                        container: trees)
    children = app(const("Chain.nil"), tree)
    2.times { children = app(const("Chain.cons"), tree, const("leaf"), children) }
    node = app(const("node"), children)
    sum = lam(tree, lam(trees, lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))))
    leaves = app(const("Tree.rec", 1), lam(tree, @n), lam(trees, @n),
                 nat(1), lam(trees, lam(@n, var(0))), nat(0), sum)
    assert @k.check(app(leaves, node), @n)
    assert_equal nat(2), @k.whnf(app(leaves, node))
  end

  def test_parameterized_nested_type
    tree = const("Rose", :u)
    list = const("List", :u)
    type = sort([:succ, :u])
    tip = forall(type) { |a| pi(a, app(tree, a)) }
    node = forall(type) { |a| pi(app(list, app(tree, a)), app(tree, a)) }
    @k.nested_inductive("Rose", pi(type, type), { "tip" => tip, "node" => node },
                        parameters: 1, levels: [:u])
    t = app(const("Rose", 0), @n)
    ts = app(const("List", 0), t)
    one = app(const("tip", 0), @n, nat(8))
    xs = app(const("List.cons", 0), t, one, app(const("List.nil", 0), t))
    value = app(const("node", 0), @n, xs)
    sum = lam(t, lam(ts, lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))))
    rec = app(const("Rose.rec", 1, 0), @n, lam(t, @n), lam(ts, @n),
              lam(@n, var(0)), lam(ts, lam(@n, var(0))), nat(0), sum)
    assert @k.check(app(rec, value), @n)
    assert_equal nat(8), @k.whnf(app(rec, value))
  end

  def test_double_nesting
    tree = const("Rose")
    list = const("List", 0)
    row = app(list, tree)
    grid = app(list, row)
    @k.nested_inductive("Rose", sort(1), { "tip" => tree, "rows" => pi(grid, tree) })
    singleton = lambda do |type, x|
      app(const("List.cons", 0), type, x, app(const("List.nil", 0), type))
    end
    value = app(const("rows"), singleton[row, singleton[tree, const("tip")]])
    sum = lambda do |a, xs|
      lam(a, lam(xs, lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))))
    end
    rec = app(const("Rose.rec", 1), lam(tree, @n), lam(grid, @n), lam(row, @n),
              nat(1), lam(grid, lam(@n, var(0))), nat(0), sum[row, grid], nat(0), sum[tree, row])
    assert @k.check(app(rec, value), @n)
    assert_equal nat(1), @k.whnf(app(rec, value))
  end

  def test_equality_elimination
    eq = app(const("Eq", 1), @n, nat(3))
    motive = lambda_of(@n) { |x| lam(app(eq, x), @n) }
    rec = app(const("Eq.rec", 1, 1), @n, nat(3), motive, nat(8), nat(3))
    h = @k.declare("h", app(eq, nat(3)))
    assert @k.check(app(rec, h), @n)
    assert_equal nat(8), @k.whnf(app(rec, h))
    assert_raises(MiniLean::Error) { @k.infer(app(rec, nat(3))) }
  end

  def test_empty_inductive
    empty = const("Empty")
    @k.inductive({ "Empty" => [sort(0), {}] })
    absurd = app(const("Empty.rec", 1), lam(empty, @n))
    assert @k.check(absurd, pi(empty, @n))
  end
end
