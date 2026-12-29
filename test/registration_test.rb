# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/quotient_probe"
require_relative "../tools/parameter_probe"

class RegistrationTest < Minitest::Test
  include MiniLean::Terms

  def assert_unknown(checker, name)
    error = assert_raises(MiniLean::Error) { checker.level_params(name) }
    assert_equal :unknownConstant, error.kind
  end

  def test_field_type_can_reduce_by_recursion_on_a_parameter
    k = MiniLean::Prelude.new
    n = const("Nat")
    # F 0 = Nat, F (i+1) = F i。未知の i では Nat.rec のまま止まる。
    motive = lam(n, sort(1))
    step = lam(n, lam(sort(1), var(0)))
    field = app(const("Nat.rec", 2), motive, n, step, var(0))
    header = pi(n, sort(1))
    ctor = pi(n, pi(field, app(const("Packet"), var(1))))
    k.inductive({ "Packet" => [header, { "Packet.mk" => ctor }] }, parameters: 1)

    packet = app(const("Packet.mk"), nat(0), nat(7))
    assert_equal app(const("Packet"), nat(0)), k.infer(packet)
    assert_raises(MiniLean::Error) { k.infer(local) }
  end

  def test_generated_rule_must_preserve_the_type_of_the_recursor_call
    k = MiniLean::Prelude.new
    # 故障を模擬する。分岐の結果を無視し、どの motive に対しても 0 を返す。
    def k.rule_body(prefix, _position, branch, _levels)
      close(prefix + branch.fields, nat(0), "lam")
    end
    before = k.constant_names
    error = assert_raises(MiniLean::Error) do
      k.inductive({ "Flag" => [sort(1), { "Flag.on" => const("Flag") }] })
    end
    assert_equal "generated recursor computation rule for 'Flag.on' is not type-preserving", error.message
    assert_equal before, k.constant_names
    assert_unknown(k, "Flag.rec")
    assert k.declare("Flag", sort(1))
  end

  def test_nested_rule_is_checked_even_when_beta_reduction_discards_the_error
    k = MiniLean::Prelude.new
    # β 簡約後は元の規則と同じ。簡約前には Nat の位置に Prop がある。
    def k.rule_body(prefix, position, branch, levels)
      rhs = super
      # 規則を作る時点では List.nil に対応する補助構成子の名前になっている。
      return rhs unless branch.name.end_with?(".nil")
      app(lam(const("Nat"), rhs), sort(0))
    end
    tree = const("Tree")
    node = pi(app(const("List", 0), tree), tree)
    before = k.constant_names
    error = assert_raises(MiniLean::Error) do
      k.inductive({ "Tree" => [sort(1), { "Tree.node" => node }] })
    end
    assert_equal :appTypeMismatch, error.kind
    assert_equal before, k.constant_names
    assert_unknown(k, "Tree.rec_1")
    assert k.declare("Tree", sort(1))
  end

  def test_recursor_uses_field_names_and_keeps_macro_scopes_at_the_end
    k = MiniLean::Prelude.new
    tree = const("Tree")
    child = pi(tree, tree, name: "child._@._internal._hyg.0")
    k.inductive({ "Tree" => [sort(1), { "Tree.step" => child }] })
    rec = k.constant_info("Tree.rec").type
    assert_equal ["motive", "implicit"], rec.drop(3)
    assert_equal ["step", "default"], rec[2].drop(3)
    assert_equal ["child_ih._@._internal._hyg.0", "default"], rec[2][1][2].drop(3)
    assert_equal ["t", "default"], rec[2][2].drop(3)
  end

  def test_empty_family_motive_is_not_inferred_from_the_result
    k = MiniLean::Prelude.new
    k.inductive({ "VoidCase" => [sort(1), {}] })
    assert_equal ["motive", "default"], k.constant_info("VoidCase.rec").type.drop(3)
  end

  def test_quotient_registration_preserves_the_next_heartbeat
    assert_equal ["QLIMIT budget ok true", "QLIMIT cancel ok true"], QuotientProbe.limit_cases
  end

  def test_builtin_quotient_signatures_are_well_typed
    parent = QuotientProbe.prepare("valid")
    child = parent.add_decl_core(:quotient)
    %w[Quot Quot.mk Quot.lift Quot.ind].each do |name|
      assert_unknown(parent, name)
      info = child.constant_info(name)
      child.with_levels(info.levels) { refute_nil child.universe(info.type) }
    end
  end

  def test_quotient_needs_equality_and_one_reflexive_constructor
    %w[missing axiom empty two extra mono type beta].each do |mode|
      k = QuotientProbe.prepare(mode)
      refute QuotientProbe.accepted?(k), mode
      assert_unknown(k, "Quot")
    end
    assert QuotientProbe.accepted?(QuotientProbe.prepare("valid"))
  end

  def test_quotient_reports_missing_equality_and_duplicate_names
    assert_equal "QUOT missing false unknownConstant Eq", QuotientProbe.report("missing")
    assert_equal "QUOT axiom false other failed to initialize quot module, environment does not have 'Eq' type",
                 QuotientProbe.report("axiom")
    assert_equal "QUOT Quot.ind false alreadyDeclared Quot.ind", QuotientProbe.report("Quot.ind")
  end

  def test_last_collision_does_not_leave_earlier_declarations
    k = QuotientProbe.prepare("Quot.ind")
    e = assert_raises(MiniLean::Error) { k.install_quotient(include_sound: false) }
    assert_equal :alreadyDeclared, e.kind
    assert_equal sort(0), k.infer(const("Quot.ind"))
    %w[Quot Quot.mk Quot.lift].each { |name| assert_unknown(k, name) }
  end

  def test_sound_is_separate_and_registration_is_idempotent
    k = QuotientProbe.prepare("Quot.sound")
    2.times { k.install_quotient(include_sound: false) }
    assert_equal sort(0), k.infer(const("Quot.sound"))
    assert_equal %i[u v], k.level_params("Quot.lift")
  end

  def test_no_computation_rule_before_registration
    k = MiniLean::Checker.new
    x = const("x")
    representative = app(const("Quot.mk"), x, x, x)
    call = app(const("Quot.lift"), x, x, x, x, x, representative)
    assert_equal call, k.whnf(call)
  end

  def test_rollback_when_computation_is_interrupted
    k = QuotientProbe.prepare("valid")
    cancel = lambda do
      k.level_params("Quot.mk")
      true
    rescue MiniLean::Error
      false
    end
    assert_raises(MiniLean::Interrupted) do
      k.with_limits(cancelled: cancel) { k.install_quotient }
    end
    assert_unknown(k, "Quot")
    assert_unknown(k, "Quot.mk")
    assert QuotientProbe.accepted?(k)
  end

  def test_recursor_level_and_operator_have_separate_names
    k = MiniLean::Checker.new
    levels = %i[u u_1 result succ max imax]
    family = sort([:succ, [:max, :succ, [:imax, :max, :imax]]])
    k.inductive({ "T" => [family, {}] }, levels: levels)
    assert_equal [:u_2, *levels], k.level_params("T.rec")
    assert_equal sort(4), k.infer(const("T", 0, 0, 0, 1, 2, 3))
    k.level_params("T").clear
    assert_equal levels, k.level_params("T")
  end

  def test_mutual_propositions_and_constructor_visibility
    assert_equal 0, ParameterProbe.elimination_arity(0)
    assert_equal 1, ParameterProbe.elimination_arity(1)
    assert_equal 1, ParameterProbe.elimination_arity(:w)
    refute ParameterProbe.sibling_visible?
  end

  def test_same_name_at_another_level_is_still_a_duplicate
    k = MiniLean::Checker.new
    k.declare("A", sort(1), levels: [0])
    error = assert_raises(MiniLean::Error) { k.declare("A", sort(1), levels: [1]) }
    assert_equal :alreadyDeclared, error.kind
    assert_equal sort(1), k.infer(const("A", 0))
  end

  def test_inductive_registration_restores_environment_on_external_abort
    k = MiniLean::Checker.new
    family = { "Flag" => [sort(1), { "Flag.on" => const("Flag") }] }
    cancel = lambda do
      k.level_params("Flag.on")
      raise IOError, "external abort"
    rescue MiniLean::Error
      false
    end
    assert_raises(IOError) { k.with_limits(cancelled: cancel) { k.inductive(family) } }
    %w[Flag Flag.on Flag.rec].each { |name| assert_unknown(k, name) }
    k.inductive(family)
    assert_equal const("Flag"), k.infer(const("Flag.on"))
  end

  def test_mutual_prop_recursor_cannot_eliminate_into_type
    k = MiniLean::Checker.new
    k.inductive({ "Left" => [sort(0), { "Left.intro" => const("Left") }],
                  "Right" => [sort(0), {}] })
    assert_raises(MiniLean::Error) { k.infer(const("Left.rec", 1)) }
    assert_equal pi(const("Left"), sort(0), name: "t"), k.infer(const("Left.rec"))[1]
    assert_equal pi(const("Left"), sort(0), name: "t"), k.infer(const("Right.rec"))[1]
  end
end
