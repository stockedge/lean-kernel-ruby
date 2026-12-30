# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/diagnostic_probe"
require_relative "../tools/info_probe"
require_relative "../tools/def_eq_probe"
require_relative "../tools/nat_size_probe"

class DiagnosticTest < Minitest::Test
  include MiniLean::Terms

  def test_whnf_with_exhausted_budget
    same = %w[hole annotated sort pi bound free nat string]
    timeout = %w[ofNat lambda beta const let projection]
    expected = same.map { |name| "#{name} same" } + timeout.map { |name| "#{name} timeout" }
    assert_equal expected.sort, DiagnosticProbe.whnf_budget_cases.sort
  end

  def test_prop_checks_skip_normalization_of_the_discarded_imax_branch
    checker = MiniLean::Checker.new
    checker.polymorphic("P", [], sort([:imax, [:max, 1, 2], 0]))
    %w[p q].each { |name| checker.polymorphic(name, [], const("P")) }
    calls = 0
    trace = TracePoint.new(:call) do |event|
      calls += 1 if event.method_id == :normal && event.self == MiniLean::Levels
    end
    trace.enable do
      assert checker.kernel_is_def_eq?(const("p"), const("q"))
      checker.theorem("t", const("P"), const("p"))
    end
    assert_equal 0, calls
  end

  def test_sort_error_keeps_the_expression_supplied_to_ensure_sort
    assert_equal ["SORTERROR literal true true true", "SORTERROR alias true true true"],
                 DiagnosticProbe.sort_error_cases
  end

  def test_scope_is_checked_when_conversion_needs_a_type
    loose = MiniLean::Diagnostics::LOOSE_VARIABLE
    assert_equal [
      "SCOPEEQ left #{loose}", "SCOPEEQ right true", "SCOPEEQ same true",
      "SCOPEEQ missing #{loose}", "SCOPEEQ let #{loose}",
      "SCOPEEQ bound true", "SCOPEEQ outside #{loose}",
      "SCOPEEQ reflectLoose true", "SCOPEEQ mulRight true", "SCOPEEQ mulLeft #{loose}",
      "SCOPEEQ reflectOuter true",
      "SCOPEEQ reflectMixed #{loose}", "SCOPEEQ reflectFree true", "SCOPEEQ reflectBoth #{loose}"
    ], DiagnosticProbe.scope_cases

    n = const("Nat")
    term = app(lam(n, nat(0)), var(0))
    refute @k.kernel_is_def_eq_guarded?(term, nat(0))
    assert @k.kernel_is_def_eq?(term, nat(0), [n])
  end

  def test_reflection_recognizes_bool_true_before_inference
    extra = const("Bool.true", 0)
    same = app(const("Nat.beq"), nat(0), nat(0))
    [MiniLean::Checker.new(lean_nat: true), @k].each do |kernel|
      assert kernel.kernel_is_def_eq?(same, extra)
      assert kernel.kernel_is_def_eq?(extra, const("Bool.true"))
      refute kernel.kernel_is_def_eq_guarded?(extra, same)
      refute kernel.kernel_is_def_eq_guarded?(const("Bool.false", 0), const("Bool.false"))
      assert_raises(MiniLean::Error) { kernel.kernel_check(extra) }
    end
  end

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_elimination_universe_and_k_are_separate_decisions
    levels = MiniLean::Levels
    uncertain = [:imax, 1, :w]
    refute levels.zero?(uncertain)
    refute levels.positive?(uncertain)
    assert levels.positive?([:imax, :w, 1])
    zero = [:imax, :w, [:max, 0, 0]]
    assert levels.zero?(zero)
    refute levels.positive?(zero)
    [zero, uncertain].each_with_index do |level, i|
      name = "Single#{i}"
      family = [sort(level), { "#{name}.mk" => const(name, :w) }]
      @k.inductive({ name => family }, levels: [:w])
      rec = @k.find_constant("#{name}.rec")
      assert_equal 2, rec.levels.size
      assert_equal i.zero?, rec.details[:k]
    end
  end

  def test_mutual_headers_reduce_after_parameter_extraction
    plain = pi(@n, sort(1))
    hidden = bind(sort(2), plain, var(0))
    first = ["LeftFamily", [plain, {}]]
    second = ["RightFamily", [hidden, {}]]
    error = assert_raises(MiniLean::Error) { @k.inductive([second, first], parameters: 1) }
    assert_equal "invalid inductive datatype declaration, incorrect number of parameters", error.message
    @k.inductive([first, second], parameters: 1)
    assert_equal hidden, @k.infer(const("RightFamily"))
    assert @k.find_constant("RightFamily.rec")
    assert_equal sort(1), @k.infer(app(const("RightFamily"), nat(0)))
  end

  def test_inductive_name_collisions_preserve_input_order
    ctor = ["shared", const("ProbeA")]
    a = ["ProbeA", [sort(1), [ctor]]]
    b = ["ProbeB", [sort(1), [["shared", const("ProbeB")]]]]
    duplicate = [["ProbeA", [sort(1), [ctor, ctor]]]]
    error = assert_raises(MiniLean::Error) { @k.inductive(duplicate) }
    assert_equal :other, error.kind
    assert_equal "duplicate constructor name 'shared'", error.message
    [[a, b], [a, a]].each do |group|
      error = assert_raises(MiniLean::Error) { @k.inductive(group) }
      assert_equal :alreadyDeclared, error.kind
      %w[ProbeA ProbeB shared ProbeA.rec].each { |name| assert_nil @k.find_constant(name) }
    end
    @k.inductive([a])
    assert_equal const("ProbeA"), @k.infer(const("shared"))
  end

  def test_mutual_header_errors_precede_body_checks
    member = { name: "Group.a", safety: :unsafe, type: @n, value: const("Missing") }
    error = assert_raises(MiniLean::Error) { @k.add_decl_core(:mutual, members: [member, member]) }
    assert_equal :other, error.kind
    assert_equal "invalid mutual definition, duplicate declaration name 'Group.a'", error.message
    assert_nil @k.find_constant("Group.a")

    %i[add_decl_core add_decl_without_checking].each do |operation|
      empty = assert_raises(MiniLean::Error) { @k.public_send(operation, :mutual, members: []) }
      assert_equal "invalid empty mutual definition", empty.message
      safe = assert_raises(MiniLean::Error) do
        @k.public_send(operation, :mutual, members: [member.merge(safety: :safe)])
      end
      assert_equal "invalid mutual definition, declaration is not tagged as unsafe/partial", safe.message
    end
  end

  def test_let_dependencies_across_unused_definitions
    body = lam(var(0), var(0))
    term = bind(sort(1), @n, bind(@n, nat(0), bind(sort(1), var(1), body)))
    assert_equal bind(sort(1), @n, bind(sort(1), var(0), pi(var(0), var(1)))), @k.infer(term)
    assert_equal lam(@n, var(0)), @k.whnf(term)
    assert_equal var(0), @k.whnf(bind(@n, var(0), bind(@n, var(0), var(0))))
    deep = 20_000.times.reduce(nat(0)) { |tail, _| bind(@n, nat(1), tail) }
    assert_equal nat(0), @k.kernel_whnf(deep)
  end

  def test_deep_beta_avoids_capture
    body = 20_000.times.reduce(var(20_000)) { |term, _| lam(sort(0), term) }
    reduced = @k.whnf(app(lam(sort(0), body), var(1)))
    20_000.times { reduced = reduced.fetch(2) }
    assert_equal var(20_001), reduced

    shared = var(0)
    term = bind(shared, shared, shared, name: "x")
    assert_equal bind(sort(0), sort(0), shared, name: "x"), substitute(term, sort(0))
  end

  def test_infer_deep_polymorphic_constant
    domain = sort(:u)
    type = 20_000.times.reduce(domain) { |body, _| pi(domain, body) }
    @k.polymorphic("Deep", [:u], type)
    result = @k.infer(const("Deep", 1))
    expected = 20_000.times.reduce(sort(1)) { |body, _| pi(sort(1), body) }
    assert @k.kernel_is_def_eq?(result, expected)
    shared = result[1]
    assert_equal sort(1), shared
    20_000.times do
      flunk "missing or unshared domain" unless result.first == "pi" && result[1].equal?(shared)
      result = result[2]
    end
    assert_same shared, result
    assert_equal sort(:u), domain
  end

  def test_exported_name_components_keep_literal_quotes
    levels = MiniLean::Levels
    assert_equal [[1], ["a.b"]], levels.name_order_key("«a.b»")
    assert_equal [[1], ["«a.b»"]], levels.name_order_key("«~#«a.b%BB»")
    assert_equal [[1], ["~#«a.b%BB"]], levels.name_order_key("«~#~#«a.b%25BB»")
    assert_equal [[0, 1], ["a.b»", 2]], levels.name_order_key("«~#a.b%BB».2")
  end

  def test_kernel_universe_order_changes_declaration_acceptance
    params = %i[z a.a]
    x, y = params.map { |name| [:succ, name] }
    source = @k.polymorphic("Source", params, sort([:max, x, y]))
    error = assert_raises(MiniLean::Error) do
      @k.add_decl_core(:definition, name: "Target", levels: params, type: sort([:imax, x, y]), value: source)
    end
    assert_equal :declTypeMismatch, error.kind
    child = @k.add_decl_core(:definition, name: "Target", levels: params, type: sort([:imax, y, x]), value: source)
    assert child.find_constant("Target")
  end

  def test_universe_name_order
    names = %i[[anonymous] 3 «» a a.2 a.10 a.«2» a.a a.b.12 a.z «a.b» z z.1 z.1.tail z.10.3 z.a «λ»]
    names.each_cons(2) do |a, b|
      assert_equal [:max, a, b], MiniLean::Levels.normal([:max, b, a])
      x, y = [:mvar, a.to_s], [:mvar, b.to_s]
      assert_equal [:max, x, y], MiniLean::Levels.normal([:max, y, x])
    end
    x, y = [:mvar, "u"], [:mvar, :u]
    assert MiniLean::Levels.equal?([:max, x, y], [:max, y, x])
  end

  def test_deep_imax
    level = 20_000.times.reduce(:v) { |right, _| [:imax, :u, right] }
    refute MiniLean::Levels.positive?(level)
    result = MiniLean::Levels.normal(level)
    copy = 20_000.times.reduce(:v) { |right, _| [:imax, :u, right] }
    assert MiniLean::Levels.equal?(copy, result)
    assert MiniLean::Levels.leq?(:v, level)
    refute MiniLean::Levels.leq?(:u, level)
    other = 20_000.times.reduce(:w) { |right, _| [:imax, :u, right] }
    candidates = [:max, other, [:max, level, [:succ, copy]]]
    expected = [:max, [:succ, level], other]
    assert MiniLean::Levels.same_tree?(expected, MiniLean::Levels.normal(candidates))
    refute MiniLean::Levels.equal?(level, other)
    20_000.times { result = result.fetch(2) }
    assert_equal :v, result
    assert MiniLean::Levels.positive?([:max, level, 1])
  end

  def test_imax_can_fit_across_both_branches_of_max
    field = [:imax, :u, :v]
    refute MiniLean::Levels.leq?(field, :u)
    refute MiniLean::Levels.leq?(field, :v)
    assert MiniLean::Levels.leq?(field, [:max, :u, :v])
    refute MiniLean::Levels.leq?(field, [:max, :u, :w])
  end

  def test_inference_reuses_equal_parameter_names_but_preserves_substitution_identity
    other = MiniLean::Levels::Parameter.new(:u)
    raw = sort([:max, :u, 0])
    @k.polymorphic("CachedSort", %i[u v], raw)
    first = const("CachedSort", :u, [:succ, :u])
    second = const("CachedSort", other, [:succ, other])
    different = const("CachedSort", other, [:succ, [:max, :u, 0]])

    assert_equal raw, @k.kernel_check(lam(first, second))[2]
    assert_equal sort(other), @k.kernel_check(lam(second, first))[2]
    assert_equal sort(other), @k.kernel_check(lam(first, different))[2]
    assert_equal sort(other), @k.kernel_check(second)
    assert_equal raw, @k.kernel_check(first)
  end

  def test_universe_merge_preserves_the_left_node_for_later_substitution
    levels = MiniLean::Levels
    u = levels::Parameter.new(:u)
    other = levels::Parameter.new(:u)
    %i[max imax].each do |op|
      [[u, other], [other, u], [u, u], [other, other]].each do |left, right|
        chosen = levels.replace_level([op, :a, :b], a: left, b: right)
        assert_same left, chosen
        raw = [:max, u, 0]
        result = levels.replace_level(raw, u: chosen)
        assert_same left.equal?(u) ? raw : other, result
      end
    end
    assert_same u, levels.imax([:succ, 0], u)
  end

  def test_parameter_identity_is_explicit_even_within_one_term
    levels = MiniLean::Levels
    u = levels::Parameter.new(:u)
    other = levels::Parameter.new(:u)
    assert_equal u, other
    refute_same u, other
    assert levels.equal?(u, :u)
    assert levels.same_tree?([:succ, :u], [:succ, other])
    assert_equal 0, levels.compare_levels(u, :u)
    assert_equal :u, levels.params(u).first
    assert_raises(ArgumentError) { levels::Parameter.new("u") }

    # 同じ宣言内でも、一方の max だけを再構築する。
    left = [:max, u, 0]
    right = [:max, other, 0]
    type = pi(sort(left), sort(right))
    env = @k.add_decl_core(:axiom, name: "TwoNodes", levels: [:u], type: type)
    assert_equal pi(sort(left), sort(u)), env.kernel_check(const("TwoNodes", u))
    assert_equal pi(sort(other), sort(right)), env.kernel_check(const("TwoNodes", other))
    assert_equal pi(sort(1), sort(1)), env.kernel_check(const("TwoNodes", 1))
    assert_raises(MiniLean::Error) { @k.polymorphic("Missing", [], sort(u)) }
  end

  def test_inductive_uses_parameter_names_for_uniformity
    u = MiniLean::Levels::Parameter.new(:u)
    result = const("Marker", MiniLean::Levels::Parameter.new(:u))
    @k.inductive({ "Marker" => [sort([:succ, u]), { "Marker.mk" => result }] }, levels: [:u])
    assert_equal const("Marker", 1), @k.kernel_check(const("Marker.mk", 1))
  end

  def test_universe_substitution_preserves_unchanged_branches
    left = [:max, :u, 0]
    level = [:imax, left, :v]
    assert_same level, MiniLean::Levels.replace_level(level, u: :u, v: :v)
    assert_same level, MiniLean::Levels.replace_level(level, w: 1)
    result = MiniLean::Levels.replace_level(level, u: :u, v: :w)
    assert_same left, result[1]
    assert_equal [:imax, left, :w], result
    assert_equal :w, MiniLean::Levels.replace_level(left, u: :w)
    @k.polymorphic("RawLevel", [:u], sort(left))
    assert_equal sort(left), @k.kernel_check(const("RawLevel", :u))
    assert_equal sort(:w), @k.kernel_check(const("RawLevel", :w))
    @k.with_levels([:u]) do
      assert_equal sort(:u), @k.infer(const("RawLevel", :u))
    end
  end

  def test_deep_and_shared_universe_levels
    deep = 20_000.times.reduce(:u) { |level, _| [:succ, level] }
    assert_equal [:u], MiniLean::Levels.params(deep)
    refute MiniLean::Levels.has_mvar?(deep)
    assert_equal 20_001, MiniLean::Levels.replace_level(deep, u: 1)

    shared = 80.times.reduce([:max, :v, :u]) { |level, _| [:max, level, level] }
    assert_equal %i[v u], MiniLean::Levels.params(shared)
    assert_equal [:max, :u, :v], MiniLean::Levels.normal(shared)
    chain = 20_000.times.reduce(:v) { |level, _| [:max, level, :u] }
    assert_equal [:max, :u, :v], MiniLean::Levels.normal(chain)
    assert_equal 3, MiniLean::Levels.replace_level(shared, u: 2, v: 3)
    assert MiniLean::Levels.has_mvar?([:imax, shared, [:mvar, "missing"]])
  end

  def test_max_normalizes_to_a_right_associated_tree
    last = [:succ, [:mvar, "u"]]
    pair = [:max, :u, :v]
    assert_equal [:max, :u, [:max, :v, last]], MiniLean::Levels.normal([:max, pair, last])
    refute @k.kernel_is_def_eq?(sort([:max, pair, last]), sort([:imax, pair, last]))
    refute @k.kernel_is_def_eq?(sort([:max, pair, [:succ, :w]]), sort([:imax, pair, [:succ, :w]]))
  end

  def test_universe_holes_are_distinct_from_parameters
    u = [:mvar, "u"]
    assert_equal sort([:succ, u]), @k.kernel_check(sort(u))
    refute @k.kernel_is_def_eq?(sort(:u), sort(u))
    assert @k.kernel_is_def_eq?(sort([:max, u, :u]), sort([:max, :u, u]))
    assert_equal sort(u), Signature.new("T", ["sort", ["levelMVar", "u"]], []).type
    assert_equal sort(u), MiniLean::Levels.replace(sort(u), u: 1)
    term = const("List", [:imax, 1, u])
    error = assert_raises(MiniLean::Error) do
      @k.add_decl_core(:definition, name: "bad", type: sort(1), value: term)
    end
    assert_equal :declHasMVars, error.kind
    assert_equal ["bad", term], error.kernel_arguments.drop(1)
    assert_nil @k.find_constant("bad")
  end

  def test_lookup_checks_name_then_arity_then_safety_then_universes
    rows = DiagnosticProbe.error_order
    assert_equal "ORDER absent unknownConstant Absent", rows.first
    assert_match(/'Restricted', #1 expected, #2 provided/, rows.fetch(3))
    assert_match(/uses unsafe declaration 'Restricted'/, rows.fetch(4))
    assert_match(/undefined universe level parameter 'v'/, rows.fetch(7))
    assert_match(/duplicate universe level parameter: 'u'/, rows.fetch(8))
    assert_match(/standalone type checker does not support loose bound variables/, rows.last)
    assert_equal @n, @k.kernel_check(var(0), [@n])
    assert_equal const("List"), @k.kernel_whnf(const("List"))
  end

  def test_kernel_arguments_use_the_same_locals_as_the_reported_term
    assert DiagnosticProbe.applied_local
    assert DiagnosticProbe.dependent_scope
    error = assert_raises(MiniLean::Error) do
      @k.kernel_check(lam(@n, bind(@n, @n, var(0), name: "y"), name: "x"))
    end
    env, locals, *args = error.kernel_arguments
    assert_equal :letTypeMismatch, error.kind
    assert_equal ["x"], locals.map(&:name)
    assert_equal ["y", sort(1), @n], args
    assert_equal @n, env.in_local_context(locals).kernel_check(locals.first.variable)
  end

  def test_kernel_arguments_preserve_the_original_declaration_and_environment
    data = { name: "broken", type: @n, value: @n }
    error = assert_raises(MiniLean::Error) { @k.add_decl_core(:definition, **data) }
    @k.declare("broken", @n, nat(1))
    env, decl, actual = error.kernel_arguments
    assert_nil env.find_constant("broken")
    assert_equal data.merge(kind: :definition), decl
    assert_equal sort(1), actual
    assert_equal [], MiniLean::Interrupted.new.kernel_arguments
    assert_equal ["custom"], MiniLean::Error.new("custom").kernel_arguments
  end

  def test_kernel_whnf_preserves_the_environment_on_failure
    empty = MiniLean::Checker.new
    error = assert_raises(MiniLean::Error) { empty.kernel_whnf(proj("String", 0, string("a"))) }
    env, name = error.kernel_arguments
    assert_equal "String.ofList", name
    assert_nil env.find_constant(name)
    assert_equal nat(3), @k.kernel_whnf(app(lam(@n, var(0)), nat(3)))
  end

  def test_string_equality_when_of_list_has_no_body
    assert_equal ["DEFEQ string.forward true true", "DEFEQ string.reverse true true",
                  "DEFEQ string.different false false", "DEFEQ string.empty true true",
                  "DEFEQ string.other false false", "DEFEQ string.nul true true",
                  "DEFEQ string.prefix false false", "DEFEQ string.skip false false"],
                 DefEqProbe.string_cases(@k)
    refute_nil @k.find_constant("String.ofList").value
  end

  def test_rule_structure_keeps_variable_indices_and_domains
    plain = lam(@n, var(0))
    named = lam(@n, var(0), name: "n", info: :strictImplicit)
    assert_equal plain, MiniLean::Terms.structure(named)
    refute_equal plain, MiniLean::Terms.structure(lam(@n, var(1), name: "n"))
    refute_equal plain, MiniLean::Terms.structure(lam(sort(1), var(0), name: "n"))
  end

  def test_lambda_annotations_survive_inference_and_substitution
    expected = %w[default implicit strictImplicit instImplicit].map { |info| "BINDER #{info} true true" }
    assert_equal expected, DiagnosticProbe.binder_cases
    identity = lam(sort(1), lam(var(0), var(0), name: "x"), name: "T", info: :implicit)
    assert_equal pi(sort(1), pi(var(0), var(1), name: "x"), name: "T", info: :implicit),
                 @k.kernel_check(identity)
    assert_equal lam(@n, var(0), name: "x"), @k.whnf(app(identity, @n))
    assert_raises(MiniLean::Error) { @k.kernel_check(["lam", @n, var(0), "x", "invalid"]) }
  end

  def test_deep_aliases_share_the_reduced_function_type
    assert_equal "ALIASES 2048 1 1", DiagnosticProbe.alias_chain(2048)
    term = @n
    100.times { |i| term = @k.definition("Deep#{i}", sort(1), term) }
    assert_raises(MiniLean::HeartbeatExceeded) do
      @k.with_limits(max_heartbeats: 20) { @k.whnf(term) }
    end
    assert_equal @n, @k.whnf(term)
  end

  def test_unchecked_alias_cycle_is_reported
    a = @k.add_decl_without_checking(:definition, name: "A", type: sort(1), value: const("B"))
    b = a.add_decl_without_checking(:definition, name: "B", type: sort(1), value: const("A"))
    assert_raises(MiniLean::DepthExceeded) { b.whnf(const("A")) }
  end

  def test_diagnostic_branches_share_no_mutable_counts
    off = @k.get_diagnostics
    assert_same off, off.record_unfold("A")
    one = @k.enable_diag.get_diagnostics.record_unfold("A")
    branch = @k.set_diagnostics(one)
    refute @k.diagnostics_enabled?
    assert branch.diagnostics_enabled?
    assert_empty branch.reset_diag.unfold_counts
    assert_equal({ "A" => 1 }, branch.unfold_counts)
    assert_equal({ "A" => 2 }, one.record_unfold("A").unfold_counter)
    assert_raises(FrozenError) { one.unfold_counter.clear }
  end

  def test_nondep_is_retained_by_substitution_but_not_by_infer_let
    term = bind(@n, var(0), var(0), name: "x", nondep: true)
    closed = substitute(term, nat(0))
    assert_equal ["let", @n, nat(0), var(0), "x", true], closed
    plain = bind(@n, nat(0), var(0), name: "x")
    refute_equal MiniLean::Terms.structure(plain), MiniLean::Terms.structure(closed)
    assert @k.kernel_is_def_eq?(closed, plain)
    assert_equal ["LOCAL false true true false true", "LETEXPR false true false true",
                  "LOCAL true true true false true", "LETEXPR true true false false"],
                 DiagnosticProbe.nondep_cases
  end

  def test_nondep_local_value_is_hidden_for_display_but_available_to_reduction
    error = assert_raises(MiniLean::Error) do
      @k.assuming(@n, nat(7), name: "x", nondep: true) do |x|
        @k.kernel_check(app(x, nat(1)))
      end
    end
    entry = error.scope.entries.fetch(0)
    assert_equal "x", entry.name
    assert_nil entry.visible_value
    assert_equal nat(7), entry.visible_value(allow_nondep: true)
    branch = error.environment.in_local_context([entry])
    assert_equal nat(7), branch.whnf(entry.variable)
    assert_raises(MiniLean::Error) { @k.assuming(@n, nondep: true) { flunk } }
  end

  def test_dependent_scope_uses_free_variables_for_the_error_and_local_types
    assert DiagnosticProbe.dependent_scope
  end

  def test_recheck_the_offending_argument_in_an_independent_context
    body = bind(var(1), var(0), app(const("Nat.succ"), var(0)), name: "y")
    term = lam(sort(1), lam(var(0), body, name: "x"), name: "T")
    error = assert_raises(MiniLean::Error) { @k.kernel_check(term) }
    scope = error.scope
    t, x, y = scope.entries
    branch = error.environment.in_local_context(scope.entries)
    assert_equal t.variable, branch.kernel_check(scope.details.fetch(:term))
    assert_equal x.variable, branch.whnf(y.variable)
    again = assert_raises(MiniLean::Error) { branch.kernel_check(scope.details.fetch(:application)) }
    assert_equal scope.entries, again.scope.entries
    assert_raises(MiniLean::Error) { @k.kernel_check(y.variable) }
    assert_raises(MiniLean::Error) { @k.in_local_context([t, t]) }
    assert_raises(MiniLean::Error) { @k.in_local_context([x, t]) }
    assert_raises(MiniLean::Error) { @k.in_local_context([t, x, y.with(value: nat(0))]) }
  end

  def test_shadowed_binders_have_distinct_identities_in_the_diagnostic_scope
    bad = app(const("Nat.succ"), var(1))
    fn = lam(sort(1), lam(@n, bad, name: "x"), name: "x", info: :strictImplicit)
    error = assert_raises(MiniLean::Error) { @k.kernel_check(fn) }
    outer, inner = error.scope.entries
    assert_equal %w[x x], [outer.name, inner.name]
    refute_equal outer.variable, inner.variable
    assert_equal "strictImplicit", outer.info
    assert_equal outer.variable, error.scope.details.fetch(:term)
    assert_equal var(1), error.details.fetch(:term)
    assert_same error.scope, error.scope
    assert_equal :constructor, error.environment.constant_info("Nat.succ").kind
  end

  def test_scope_retains_external_locals_after_their_block_ends
    saved = nil
    error = assert_raises(MiniLean::Error) do
      @k.assuming(sort(1)) do |t|
        saved = t
        @k.kernel_check(lam(t, app(const("Nat.succ"), var(0)), name: "x"))
      end
    end
    type, arg = error.scope.entries
    assert_equal saved, type.variable
    assert_equal saved, arg.type
    assert_equal arg.variable, error.scope.details.fetch(:term)
    assert_raises(MiniLean::Error) { @k.infer(saved) }
  end

  def test_named_let_keeps_names_across_substitution_and_dependency_closing
    term = bind(@n, var(0), var(0), name: "count")
    closed = substitute(term, nat(3))
    assert_equal bind(@n, nat(3), var(0), name: "count"), closed
    assert_equal nat(3), @k.whnf(closed)
    assert @k.equal_terms?(closed, bind(@n, nat(3), var(0), name: "other"))
    dependent = bind(sort(1), @n, lam(var(0), var(0)), name: "T")
    assert_equal bind(sort(1), @n, pi(var(0), var(1)), name: "T"), @k.infer(dependent)
  end

  def test_named_let_reports_the_failing_binder_before_extending_the_context
    inner = bind(@n, @n, var(0), name: "inner")
    error = assert_raises(MiniLean::Error) { @k.infer(bind(@n, nat(0), inner, name: "outer")) }
    assert_equal :letTypeMismatch, error.kind
    assert_equal "inner", error.details.fetch(:name)
    assert_equal ["outer"], error.context.map(&:name)
    assert_raises(MiniLean::Error) { @k.infer(["let", @n, nat(0), var(0), 3]) }
  end

  def test_mutual_headers_are_checked_in_order_before_any_body
    { earlyHeaderSafety: :unknownConstant, earlyHeaderLevels: :unknownConstant,
      sameHeaderSafety: :other, earlyBodySafety: :other }.each do |label, expected|
      assert_equal expected, DiagnosticProbe.diagnose(label, *DiagnosticProbe.cases.fetch(label)), label.to_s
    end
  end

  def test_failed_mutual_body_keeps_the_temporary_environment_for_diagnostics
    members = %w[first second].map do |name|
      { name: name, type: @n, value: name == "first" ? const("second") : @n, safety: :unsafe }
    end
    error = assert_raises(MiniLean::Error) { @k.add_decl_core(:mutual, members: members) }
    assert_equal :declTypeMismatch, error.kind
    assert_equal({ kind: :mutual, members: members }, error.declaration)
    assert_equal sort(1), error.details.fetch(:actual)
    members.each do |member|
      name = member.fetch(:name)
      assert_nil @k.find_constant(name)
      assert_equal :unsafe, error.environment.constant_info(name).safety
    end
  end

  def test_definition_hints_and_source_groups_are_independent_of_reduction
    [0, 2**32 - 1, :abbrev, :opaque].each_with_index do |hint, i|
      name = "Sample#{i}"
      group = [name, +"Peer"]
      @k.definition(name, @n, nat(i), hint: hint, all: group)
      group.last.replace("changed")
      info = @k.find_constant(name)
      assert_equal hint, info.details.fetch(:hint)
      assert_equal [name, "Peer"], info.details.fetch(:all)
      info.details[:all].last.replace("edited")
      assert_equal [name, "Peer"], @k.find_constant(name).details.fetch(:all)
      assert_equal nat(i), @k.whnf(const(name))
      assert_nil @k.find_constant("Peer")
    end
  end

  def test_constant_metadata_survives_branching_and_import
    base = @k.add_decl_core(:opaque, name: "Hidden", type: @n, value: nat(1), all: %w[Hidden Sibling])
    assert_equal({ all: %w[Hidden Sibling] }, base.find_constant("Hidden").details)
    assert_equal const("Hidden"), base.whnf(const("Hidden"))
    branch = base.add_decl_without_checking(:definition, name: "Hidden", type: @n, value: nat(2))
    assert_equal({ all: ["Hidden"], hint: 0 }, branch.find_constant("Hidden").details)
    assert_equal %w[Hidden Sibling], base.find_constant("Hidden").details[:all]
    assert_equal :ctor, base.find_constant("Quot.mk").details[:quot_kind]
    assert_equal :axiom, base.find_constant("Quot.sound").kind
  end

  def test_mutual_members_keep_their_own_source_annotations
    members = %w[F G].map do |name|
      { name: name, type: @n, value: nat(1), safety: :partial, all: [name, "Other"] }
    end
    branch = @k.add_decl_core(:mutual, members: members)
    assert_equal %w[F Other], branch.find_constant("F").details[:all]
    assert_equal %w[G Other], branch.find_constant("G").details[:all]
  end

  def test_last_argument_first_and_stuck_recursion
    k = MiniLean::Prelude.new(nat_max_bytes: 8)
    order, forward, reverse, stuck = NatSizeProbe.comparison_order(k)
    assert_equal "ORDER true false", order
    assert_match(/\AARITY other .*Nat\.pow.*LEAN_NAT_MAX_SIZE/, forward)
    assert_equal forward, reverse
    assert_equal "STUCK true", stuck
  end

  def test_guarded_equality_keeps_kernel_errors_separate_from_ruby_errors
    missing = const("Absent")
    assert @k.kernel_is_def_eq?(missing, missing)
    error = assert_raises(MiniLean::Error) { @k.kernel_is_def_eq?(missing, nat(0)) }
    assert_equal :unknownConstant, error.kind
    refute @k.kernel_is_def_eq_guarded?(missing, nat(0))
    assert @k.kernel_is_def_eq_guarded?(const("Nat.zero"), nat(0))
    @k.with_limits(cancelled: -> { raise ArgumentError, "bad callback" }) do
      assert_raises(ArgumentError) { @k.kernel_is_def_eq_guarded?(nat(0), nat(1)) }
    end
  end

  def test_constructor_eta_with_missing_arguments
    rows = DefEqProbe.eta_cases(@k)
    assert_includes rows, "DEFEQ Token.mk true true"
    assert_includes rows, "DEFEQ Wrapped.mk.reverse true true"
    assert_includes rows, "DEFEQ Counted.mk false false"
    assert_includes rows, "DEFEQ Dep.Unit false false"
  end

  def test_standalone_universes_do_not_escape_into_declarations
    assert_equal sort([:succ, :u]), @k.kernel_check(sort(:u))
    assert_raises(MiniLean::Error) { @k.kernel_check(sort(-1)) }
    assert_raises(MiniLean::Error) { @k.declare("Open", sort(:u)) }
    assert_raises(MiniLean::Error) { @k.infer(sort(:u)) }
  end

  def test_zero_is_a_constructor_until_used_as_a_number
    zero = const("Nat.zero")
    assert_equal zero, @k.whnf(zero)
    assert @k.equal_terms?(nat(0), zero)
    assert @k.equal_terms?(zero, nat(0))
    hidden_zero = app(const("Nat.rec", 1), lam(@n, @n), zero, lam(@n, lam(@n, var(0))), zero)
    assert @k.equal_terms?(hidden_zero, nat(0))
    assert_equal nat(0), @k.whnf(app(const("Nat.add"), zero, zero))
    assert_equal nat(0), @k.whnf(app(const("Nat.mul"), nat(5), zero))
  end

  def test_projection_alias_preserves_the_field_and_the_subject
    pair = const("Coordinates")
    @k.inductive({ "Coordinates" => [sort(1), { "Coordinates.mk" => pi(@n, pi(@n, pair)) }] })
    point = @k.declare("point", pair)
    other = @k.declare("otherPoint", pair)
    @k.definition("aliasPoint", pair, point)
    first = proj("Coordinates", 0, const("aliasPoint"))
    assert @k.equal_terms?(first, proj("Coordinates", 0, point))
    refute @k.equal_terms?(first, proj("Coordinates", 1, point))
    refute @k.equal_terms?(first, proj("Coordinates", 0, other))
  end

  def test_matching_projections_only_compare_the_selected_field
    k = MiniLean::Prelude.new(nat_max_bytes: 8)
    box = const("PairBox")
    k.inductive({ "PairBox" => [sort(1), { "PairBox.mk" => pi(@n, pi(@n, box)) }] })
    big = app(const("Nat.pow"), nat(2), nat(3))
    left = app(const("PairBox.mk"), big, nat(1))
    right = app(const("PairBox.mk"), nat(0), nat(1))
    other = app(const("PairBox.mk"), nat(0), nat(2))
    field = ->(x) { proj("PairBox", 1, x) }
    assert k.equal_terms?(field.call(left), field.call(right))
    refute k.equal_terms?(field.call(left), field.call(other))
    refute k.equal_terms?(field.call(right), proj("PairBox", 0, right))
    assert_raises(MiniLean::Error) { k.whnf(proj("PairBox", 0, left)) }
  end

  def test_projected_function_compares_arguments_before_unfolding
    k = MiniLean::Prelude.new(nat_max_bytes: 8)
    fn = pi(@n, @n)
    box = const("FunctionBox")
    k.inductive({ "FunctionBox" => [sort(1), { "FunctionBox.mk" => pi(fn, box) }] })
    big = app(const("Nat.pow"), nat(2), nat(3))
    k.definition("expensive", fn, lam(@n, big))
    field = proj("FunctionBox", 0, app(const("FunctionBox.mk"), const("expensive")))
    left = app(field, nat(0))
    right = app(field, app(lam(@n, var(0)), nat(0)))
    assert_equal @n, k.infer(left)
    assert_equal @n, k.infer(right)
    assert k.equal_terms?(left, right)
    assert_raises(MiniLean::Error) { k.whnf(left) }
  end

  def test_failure_preserves_the_innermost_scope
    local = nil
    error = assert_raises(MiniLean::Error) do
      @k.assuming(@n, nat(2)) do |x|
        local = x
        @k.infer(lam(@n, lam(sort(1), app(const("Nat.succ"), var(0)))))
      end
    end
    assert_equal :appTypeMismatch, error.kind
    assert_equal [sort(1), @n], error.context
    assert_equal [@n, nat(2)], error.locals.fetch(local)
    assert_raises(MiniLean::Error) { @k.infer(local) }
  end

  def test_list_rule_and_recursor_agree
    info = @k.constant_info("List.rec")
    rules = info.details.fetch(:rules)
    assert_equal %w[List.nil List.cons], rules.map { |rule| rule[:constructor] }
    assert_equal [0, 2], rules.map { |rule| rule[:fields] }
    list = app(const("List", 0), @n)
    empty = app(const("List.nil", 0), @n)
    one = app(const("List.cons", 0), @n, nat(9), empty)
    step = lam(@n, lam(list, lam(@n, app(const("Nat.succ"), var(0)))))
    prefix = [@n, lam(list, @n), nat(0), step]
    call = app(const("List.rec", 1, 0), *prefix, one)
    rhs = MiniLean::Levels.replace(rules.last[:rhs], info.levels.zip([1, 0]).to_h)
    expanded = app(rhs, *prefix, nat(9), empty)
    assert @k.check(expanded, @n)
    assert_equal nat(1), @k.whnf(expanded)
    assert_equal @k.whnf(expanded), @k.whnf(call)
  end

  def test_mutual_nonrecursive_eta_and_unit
    InfoProbe.install_families(@k)
    @k.assuming(const("LeftBox")) do |x|
      rebuilt = app(const("LeftBox.mk"), proj("LeftBox", 0, x))
      assert @k.equal_terms?(rebuilt, x)
    end
    @k.assuming(const("RightBox")) do |x|
      @k.assuming(const("RightBox")) { |y| assert @k.equal_terms?(x, y) }
    end
    rec = @k.constant_info("LeftBox.rec").details
    assert_equal [2, 2], rec.fetch_values(:motives, :minors)
    rec[:all].clear
    assert_equal %w[LeftBox RightBox], @k.constant_info("LeftBox.rec").details.fetch(:all)
    assert @k.constant_info("Fan").details.fetch(:reflexive)
  end

  def test_recursive_member_disables_unit_rule_for_the_group
    tree = const("Tree")
    tag = const("Tag")
    @k.inductive({ "Tree" => [sort(1), { "Tree.mk" => pi(tree, tree) }],
                   "Tag" => [sort(1), { "Tag.mk" => tag }] })
    assert @k.constant_info("Tag").details.fetch(:recursive)
    @k.assuming(tag) do |x|
      @k.assuming(tag) { |y| refute @k.equal_terms?(x, y) }
    end
  end

  def test_reading_a_proof_isolates_edits_from_reduction
    proof = app(const("Eq.refl", 1), @n, nat(0))
    type = app(const("Eq", 1), @n, nat(0), nat(0))
    key = @k.theorem("zeroRefl", type, proof)
    assert_nil @k.constant_info("zeroRefl").value
    info = @k.constant_info("zeroRefl", include_opaque: true)
    assert_equal proof, info.value
    info.value.last[1] = 7
    info.type.clear
    assert_equal proof, @k.constant_info("zeroRefl", include_opaque: true).value
    assert_equal type, @k.infer(key)
    assert_equal proof, @k.whnf(key)
  end

  def test_deep_opaque_value_can_be_read_without_unfolding
    value = nat(0)
    8000.times { value = app(const("Nat.succ"), value) }
    key = @k.declare("deep", @n, value, opaque: true)
    term = @k.constant_info("deep", include_opaque: true).value
    8000.times { term = term.fetch(2) }
    assert_equal nat(0), term
    assert_equal key, @k.whnf(key)
  end

  def test_failed_declarations_and_queries_do_not_commit_counts
    @k.definition("Alias", sort(1), @n)
    @k.enable_diagnostics
    @k.whnf(const("Alias"))
    assert_raises(MiniLean::Error) { @k.definition("bad", const("Alias"), const("Bool.true")) }
    assert_empty @k.unfold_counts
    @k.definition("valid", const("Alias"), nat(3))
    assert_equal({ "Alias" => 1 }, @k.unfold_counts)
    @k.unfold_counts.clear
    assert_equal 1, @k.unfold_counts.fetch("Alias")
    @k.reset_diagnostics
    assert @k.diagnostics_enabled?
    assert_empty @k.unfold_counts
  end

  def test_independent_environment_branches
    assert_equal ["BRANCH none true", "BRANCH 1 false", "BRANCH 2 false"], DiagnosticProbe.branch_cases
    branch = @k.extend_environment do |k|
      k.inductive({ "Box" => [sort(1), { "Box.mk" => pi(@n, const("Box")) }] })
    end
    assert_equal :recursor, branch.constant_info("Box.rec").kind
    assert_raises(MiniLean::Error) { @k.constant_info("Box.rec") }
    assert_raises(MiniLean::Error) do
      branch.extend_environment do |k|
        k.definition("x", @n, nat(0))
        k.definition("bad", @n, @n)
      end
    end
    assert_raises(MiniLean::Error) { branch.infer(const("x")) }
    @k.assuming(@n) do |local|
      assert_raises(MiniLean::Error) { @k.extend_environment { |k| k.infer(local) } }
    end
  end

  def test_builtin_literal_types_in_an_empty_environment
    assert_equal ["BARE nat Nat", "BARE str String", "BARE natType unknownConstant",
                  "BARE strType unknownConstant"], DiagnosticProbe.bare_cases
  end

  def test_single_constructor_projections
    DiagnosticProbe.install_projection_types(@k)
    value = app(const("ProbeIndexed.mk"), nat(7))
    field = proj("ProbeIndexed", 0, value)
    assert_equal @n, @k.infer(field)
    assert_equal nat(7), @k.whnf(field)
    @k.assuming(const("ProbeLoop")) do |tail|
      node = app(const("ProbeLoop.mk"), tail)
      next_node = proj("ProbeLoop", 0, node)
      assert_equal const("ProbeLoop"), @k.infer(next_node)
      assert_equal tail, @k.whnf(next_node)
      rebuilt = app(const("ProbeLoop.mk"), proj("ProbeLoop", 0, tail))
      refute @k.equal_terms?(rebuilt, tail)
    end
  end

  def test_projection_traverses_only_existing_fields_in_order
    DiagnosticProbe.install_projection_types(@k)
    @k.assuming(const("ProbeDependent")) do |proof|
      # 最後まで進めば範囲外だが、先に証拠からデータを取り出そうとして止まる。
      error = assert_raises(MiniLean::Error) { @k.infer(proj("ProbeDependent", 2, proof)) }
      assert_equal :invalidProj, error.kind
      assert_match(/data projection from Prop/, error.message)
    end
    value = app(const("ProbeIndexed.mk"), nat(7))
    error = assert_raises(MiniLean::Error) { @k.infer(proj("ProbeIndexed", 2**63 - 1, value)) }
    assert_equal :invalidProj, error.kind
  end

  def test_proof_projection_cannot_expose_a_hidden_witness
    DiagnosticProbe.install_projection_types(@k)
    @k.assuming(const("ProbeDependent")) do |proof|
      error = assert_raises(MiniLean::Error) { @k.infer(proj("ProbeDependent", 1, proof)) }
      assert_equal :invalidProj, error.kind
    end
    @k.assuming(const("ProbeIndependent")) do |proof|
      expected = app(const("Eq", 1), @n, nat(0), nat(0))
      assert_equal expected, @k.infer(proj("ProbeIndependent", 1, proof))
    end
  end

  def test_polymorphic_theorem_is_atomic_and_unfolds_at_each_level
    type = pi(sort(:u), pi(var(0), app(const("Eq", :u), var(1), var(0), var(0))))
    proof = lam(sort(:u), lam(var(0), app(const("Eq.refl", :u), var(1), var(0))))
    error = assert_raises(MiniLean::Error) do
      @k.theorem("refl", type, proof, levels: [:u], alternatives: [nat(0)])
    end
    assert_equal :declTypeMismatch, error.kind
    assert_raises(MiniLean::Error) { @k.infer(const("refl", 1)) }

    @k.theorem("refl", type, proof, levels: [:u])
    [0, 1, 2].each do |level|
      expected = pi(sort(level), pi(var(0), app(const("Eq", level), var(1), var(0), var(0))))
      assert_equal expected, @k.infer(const("refl", level))
      assert_equal MiniLean::Levels.replace(proof, u: level), @k.whnf(const("refl", level))
    end
  end

  def test_nat_recursor_requires_a_result_universe
    assert_raises(MiniLean::Error) { @k.infer(const("Nat.rec")) }
    assert_equal [:u], @k.level_params("Nat.rec")
  end

  def test_missing_proof_is_not_an_axiom
    p = app(const("Eq", 1), @n, nat(0), nat(1))
    assert_raises(MiniLean::Error) { @k.theorem("falseClaim", p, nil) }
    error = assert_raises(MiniLean::Error) { @k.infer(const("falseClaim")) }
    assert_equal :unknownConstant, error.kind
  end

  def test_nested_argument_keeps_its_own_diagnostic
    bad = app(const("Nat.succ"), @n)
    outer = app(const("Nat.succ"), bad)
    error = assert_raises(MiniLean::Error) { @k.declare("bad", @n, bind(@n, outer, nat(0))) }
    assert_equal bad, error.details[:application]
    assert_equal pi(@n, @n, name: "n"), error.details[:fun_type]
    assert_equal :appTypeMismatch, error.kind
    assert_equal @n, error.details[:expected]
    assert_equal sort(1), error.details[:actual]
    assert_equal @n, error.details[:term]
  end

  def test_priority
    term = app(["fvar", :x], ["mvar", :y])
    error = assert_raises(MiniLean::Error) { @k.declare("bad", @n, term) }
    assert_equal :declHasMVars, error.kind
    assert_equal "bad", error.details[:name]
    duplicate = assert_raises(MiniLean::Error) { @k.theorem("Nat", term, nil) }
    assert_equal :alreadyDeclared, duplicate.kind
  end

  def test_resource_error_classification
    error = assert_raises(MiniLean::Interrupted) do
      @k.with_limits(cancelled: -> { true }) { @k.infer(@n) }
    end
    assert_equal :interrupted, error.kind
  end
end
