# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class ExtensionTest < Minitest::Test
  def test_branches_share_history_but_not_later_changes
    a = MiniLean::EnvExtension.new(0, track_gen: true)
    b = MiniLean::EnvExtension.new(0, mode: :local, track_gen: true)
    base = MiniLean::Checker.new(extensions: [a, b])
    first = a.set_state(base, 1)
    left = a.set_state(first, 1)
    right = b.set_state(first, 2)
    assert_equal [0, 1, 2, 2], [base, first, left, right].map(&:tracked_gen)
    assert_equal [2, 0], [a.get_gen(left), b.get_gen(left)]
    assert_equal [1, 1], [a.get_gen(right), b.get_gen(right)]
    assert_equal 0, b.get_state(first)
    quiet = b.modify_state(right, bump_gen: false) { |n| n + 1 }
    assert_equal 3, b.get_state(quiet)
    assert_equal 2, quiet.tracked_gen
    assert_equal 1, b.get_gen(quiet)
  end

  def test_checked_environment_keeps_constants_and_synchronous_changes
    local = MiniLean::EnvExtension.new(0, track_gen: true)
    shared = MiniLean::EnvExtension.new(0, mode: :sync)
    base = MiniLean::Checker.new(extensions: [local, shared])
    branch = shared.set_state(local.set_state(base, 7), 9)
    added = branch.add_decl_core(:axiom, name: "A", type: base.sort(1))
    checked = added.to_kernel_env
    assert checked.contains_constant?("A")
    assert_equal [0, 9, 0], [local.get_state(checked), shared.get_state(checked), checked.tracked_gen]
    assert_equal [7, 9, 1], [local.get_state(added), shared.get_state(added), added.tracked_gen]
    assert_raises(MiniLean::Error) { shared.get_gen(added) }
    assert_raises(ArgumentError) { MiniLean::EnvExtension.new(0, mode: :sync, track_gen: true) }
    assert_raises(MiniLean::Error) { local.get_state(MiniLean::Checker.new) }
  end

  def test_worker_keeps_local_writes_separate_and_commits_checked_updates
    local = MiniLean::EnvExtension.new(10, mode: :local, track_gen: true)
    shared = MiniLean::EnvExtension.new(5, mode: :sync)
    by_name = MiniLean::EnvExtension.new(0, mode: :async_worker)
    base = MiniLean::Checker.new(extensions: [local, shared, by_name])
    job = base.add_decl_async(:axiom, name: "Job", type: base.sort(1)) do |worker|
      worker = local.set_state(worker, 99)
      worker = shared.modify_state(worker) { |n| n + 7 }
      by_name.set_state(worker, 23, async_decl: "Job")
    end
    joined = job.value
    refute base.contains_constant?("Job")
    assert_equal base.sort(1), joined.kernel_check(base.const("Job"))
    assert_equal 10, local.get_state(joined)
    assert_equal 0, joined.tracked_gen
    assert_equal 23, by_name.get_state(joined, async_decl: "Job")
    assert_equal 0, by_name.get_state(joined, mode: :local)
    main = shared.modify_state(joined) { |n| n * 2 }
    assert_equal 10, shared.get_state(main, mode: :local)
    assert_equal 24, shared.get_state(main)
    assert_equal 24, shared.get_state(main.to_kernel_env)
    assert_equal 5, shared.get_state(base)
  end

  def test_worker_failure_does_not_publish_state_or_declarations
    main = MiniLean::EnvExtension.new(0)
    state = MiniLean::EnvExtension.new(1, mode: :async_worker)
    base = MiniLean::Checker.new(extensions: [main, state])
    assert_raises(MiniLean::Error) { state.get_state(base) }
    assert_raises(ArgumentError) { MiniLean::EnvExtension.new(0, mode: :async_worker, track_gen: true) }
    [->(w) { main.set_state(w, 3) },
     ->(w) { state.set_state(w, 3, async_decl: "Other") },
     ->(_) { base }].each do |prepare|
      task = base.add_decl_async(:axiom, name: "Job", type: base.sort(1), &prepare)
      assert_raises(MiniLean::Error) { task.value }
    end
    failed = base.add_decl_async(:axiom, name: "Job", type: base.const("Missing")) do |worker|
      state.set_state(worker, 9, async_decl: "Job")
    end
    error = assert_raises(MiniLean::Error) { failed.value }
    assert_equal :unknownConstant, error.kind
    refute base.contains_constant?("Job")
    assert_equal 1, state.get_state(base, mode: :sync)
  end

  def test_signature_is_visible_before_body_and_checked_environment
    base = MiniLean::Checker.new
    job = base.begin_async_declaration(:definition, name: "Example")
    assert_nil job.find_async("Other")
    reader = Thread.new { job.find_async("Example").signature }
    type = base.sort(2)
    job.commit_signature(name: job.name, type: type)
    type[1] = 0
    assert reader.join(5)
    assert_equal base.sort(2), reader.value.type
    assert_raises(FrozenError) { reader.value.type.clear }
    refute job.ready?(:constant)
    refute base.contains_constant?(job.name)
    done = job.worker.add_decl_core(:definition, name: job.name, type: base.sort(2), value: base.sort(1))
    job.commit_const(done)
    assert_equal base.sort(1), job.constant_info.value
    assert_raises(FrozenError) { job.constant_info.value.clear }
    refute job.ready?(:checked)
    job.commit_check_env(done)
    assert_equal base.sort(2), job.value.kernel_check(base.const(job.name))
  ensure
    job&.fail_pending(RuntimeError.new("test stopped")) unless reader&.join(0)
  end

  def test_rejected_body_releases_all_waiters_without_registering_the_signature
    base = MiniLean::Checker.new
    job = base.begin_async_declaration(:definition, name: "Broken")
    gate = Queue.new
    worker = job.start(type: base.sort(1), value: base.sort(1)) do |branch|
      gate.pop
      branch
    end
    assert_equal base.sort(1), job.signature.type
    readers = [:constant_info, :value].map do |method|
      Thread.new do
        job.public_send(method)
      rescue MiniLean::Error => e
        e.kind
      end
    end
    gate << true
    assert_raises(MiniLean::Error) { worker.value }
    readers.each do |thread|
      assert thread.join(5)
      assert_equal :declTypeMismatch, thread.value
    end
    refute job.ready?(:checked)
    refute base.contains_constant?("Broken")
  ensure
    gate&.close
  end

  def test_multiple_names_are_visible_before_the_first_body_finishes
    base = MiniLean::Checker.new
    base.declare("Existing", base.sort(1))
    pending = base.async_environment
    assert_equal :axiom, pending.find_async("Existing").kind
    gate = Queue.new
    first = pending.add_decl_async(:axiom, name: "A", type: base.sort(1)) do |env|
      gate.pop
      env
    end
    second = first.add_decl_async(:definition, name: "B", type: base.sort(1), value: base.const("A"))
    refute first.contains_constant?("B")
    assert second.contains_constant?("A")
    assert_nil second.find_async("C")
    reader = Thread.new { second.find_async("B").signature }
    assert reader.join(5), "reading B's type waited for A"
    assert_equal base.sort(1), reader.value.type
    refute second.find_async("A").ready?(:checked)
    refute second.find_async("B").ready?(:constant)
    assert_raises(MiniLean::Error) { second.add_decl_async(:axiom, name: "A", type: base.sort(1)) }
    gate << true
    assert_equal base.const("A"), second.find_constant("B").value
    assert_equal base.const("A"), second.to_kernel_env.kernel_whnf(base.const("B"))
    refute first.to_kernel_env.contains_constant?("B")
    refute base.contains_constant?("A")
  ensure
    gate&.close
  end

  def test_failed_predecessor_does_not_poison_a_sibling_environment
    base = MiniLean::Checker.new
    root = base.async_environment.add_decl_async(:axiom, name: "A", type: base.sort(1))
    bad = root.add_decl_async(:definition, name: "B", type: base.sort(1), value: base.sort(1))
    later = bad.add_decl_async(:definition, name: "C", type: base.sort(1), value: base.const("B"))
    sibling = root.add_decl_async(:definition, name: "B", type: base.sort(1), value: base.const("A"))
    assert_equal base.sort(1), later.find_async("C").signature.type
    error = assert_raises(MiniLean::Error) { later.find_constant("C") }
    assert_equal :declTypeMismatch, error.kind
    assert_raises(MiniLean::Error) { later.to_kernel_env }
    assert_equal base.const("A"), sibling.to_kernel_env.kernel_whnf(base.const("B"))
    assert_nil sibling.find_async("C")
  end

  def test_later_worker_inherits_checked_extension_state
    shared = MiniLean::EnvExtension.new(1, mode: :sync)
    local = MiniLean::EnvExtension.new(1, mode: :local)
    base = MiniLean::Checker.new(extensions: [shared, local])
    first = base.async_environment.add_decl_async(:axiom, name: "A", type: base.sort(1)) do |env|
      shared.set_state(local.set_state(env, 90), 7)
    end
    second = first.add_decl_async(:axiom, name: "B", type: base.sort(1)) do |env|
      shared.modify_state(env) { |n| n + local.get_state(env) }
    end
    assert_equal 8, shared.get_state(second.to_kernel_env)
    assert_equal 7, shared.get_state(first.to_kernel_env)
    assert_equal 1, shared.get_state(base)
  end

  def test_module_visibility_hides_names_but_preserves_checked_declarations
    base = MiniLean::Checker.new
    plain = base.async_environment
    assert_same plain, plain.set_exporting(true)
    env = base.async_environment(module_mode: true)
    inside = env.add_decl_async(:axiom, name: "Hidden", type: base.sort(1), exported_kind: nil)
    outside = inside.set_exporting(true)
    refute outside.contains_constant?("Hidden")
    assert_nil outside.find_async("Hidden")
    assert_nil outside.find_constant("Hidden")
    assert inside.contains_constant?("Hidden")
    assert outside.set_exporting(false).contains_constant?("Hidden")
    assert outside.to_kernel_env.contains_constant?("Hidden")
    assert_raises(MiniLean::Error) { outside.add_decl_async(:axiom, name: "Hidden", type: base.sort(1)) }
    visible = outside.add_decl_async(:axiom, name: "Visible", type: base.sort(1))
    assert_equal :axiom, visible.find_constant("Visible").kind
    refute outside.contains_constant?("Visible")
  end

  def test_exported_theorem_signature_does_not_wait_for_or_expose_the_proof
    gate = Queue.new
    base = MiniLean::Checker.new
    base.inductive({ "True" => [base.sort(0), { "True.intro" => base.const("True") }] })
    env = base.async_environment(module_mode: true)
    inside = env.add_decl_async(:theorem, name: "Fact", type: base.const("True"),
                                value: base.const("True.intro"), exported_kind: :axiom) do |worker|
      gate.pop
      worker
    end
    outside = inside.set_exporting(true)
    reader = Thread.new { outside.find_constant("Fact") }
    assert reader.join(5), "reading the public axiom waited for the proof"
    assert_equal :axiom, reader.value.kind
    assert_equal base.const("True"), reader.value.type
    assert_nil reader.value.value
    assert outside.find_async("Fact").ready?(:constant)
    refute inside.find_async("Fact").ready?(:constant)
    gate << true
    assert_equal base.const("True.intro"), inside.find_constant("Fact").value
    assert_nil outside.find_constant("Fact").value
    assert_equal :theorem, outside.to_kernel_env.find_constant("Fact").kind
  ensure
    gate&.close
  end

  def test_partial_definition_export_waits_for_safety_and_becomes_unsafe_axiom
    gate = Queue.new
    base = MiniLean::Checker.new
    env = base.async_environment(module_mode: true)
    job = env.add_decl_async(:definition, name: "PartialAlias", type: base.sort(2), value: base.sort(1),
                             safety: :partial, exported_kind: :axiom) do |worker|
      gate.pop
      worker
    end
    private_entry = job.find_async("PartialAlias")
    public_entry = job.set_exporting(true).find_async("PartialAlias")

    refute public_entry.ready?(:constant)
    reader = Thread.new { public_entry.constant_info }
    gate << true
    assert reader.join(5), "reading the exported safety waited after the declaration finished"
    assert_equal :partial, private_entry.constant_info.safety
    assert_equal :axiom, reader.value.kind
    assert_equal :unsafe, reader.value.safety
    assert_equal :definition, job.to_kernel_env.find_constant("PartialAlias").kind
    assert_equal :partial, job.to_kernel_env.find_constant("PartialAlias").safety

    assert_raises(MiniLean::Error) do
      env.add_decl_async(:definition, name: "InvalidExportKind", type: base.sort(2), value: base.sort(1),
                         exported_kind: :theorem)
    end
  ensure
    gate&.close
  end

  def test_low_level_add_const_async_publishes_arbitrary_export_kind_separately
    base = MiniLean::Checker.new
    env = base.async_environment(module_mode: true)
    job = env.add_const_async(:axiom, name: "LowLevel", exported_kind: :definition)
    assert_equal :axiom, job.main_env.find_async("LowLevel").kind
    assert_equal :definition, job.main_env.set_exporting(true).find_async("LowLevel").kind

    type = base.sort(1)
    job.commit_signature(name: "LowLevel", type: type)
    private_env = job.async_env.add_decl_core(:axiom, name: "LowLevel", type: type)
    private_info = private_env.find_constant("LowLevel")
    public_info = MiniLean::Environment::ConstantInfo.new(
      name: "LowLevel", kind: :definition, levels: [], type: type,
      value: base.sort(0), safety: :safe, details: { hint: :opaque }
    )
    job.commit_const(private_env, info: private_info, exported_info: public_info)
    assert_equal :definition, job.exported_constant_info.kind
    assert_equal :axiom, job.main_env.find_constant("LowLevel").kind
    assert_equal :definition, job.main_env.set_exporting(true).find_constant("LowLevel").kind

    job.commit_check_env(private_env)
    assert_equal :axiom, job.main_env.to_kernel_env.find_constant("LowLevel").kind
    assert_equal type, job.main_env.to_kernel_env.kernel_check(base.const("LowLevel"))
    assert_equal private_info, job.commit_const(private_env, info: private_info, exported_info: public_info)
  end

  def test_low_level_export_signature_rejection_does_not_publish_a_partial_constant
    base = MiniLean::Checker.new
    env = base.async_environment(module_mode: true)
    job = env.add_const_async(:axiom, name: "RetryExport", exported_kind: :recursor)
    type = base.sort(1)
    job.commit_signature(name: "RetryExport", type: type)
    private_env = job.async_env.add_decl_core(:axiom, name: "RetryExport", type: type)
    private_info = private_env.find_constant("RetryExport")
    mismatch = MiniLean::Environment::ConstantInfo.new(
      name: "RetryExport", kind: :definition, levels: [], type: base.sort(0),
      value: base.sort(0), safety: :safe, details: {}
    )

    assert_raises(MiniLean::Error) do
      job.commit_const(private_env, info: private_info, exported_info: mismatch)
    end
    public_pending = job.main_env.set_exporting(true).find_async("RetryExport")
    assert public_pending.ready?(:signature)
    refute public_pending.ready?(:constant)

    valid = mismatch.dup
    valid.type = type
    job.commit_const(private_env, info: private_info, exported_info: valid)
    assert_equal :definition, public_pending.constant_info.kind
  end

  def test_low_level_export_kinds_cover_every_constant_info_kind
    base = MiniLean::Checker.new
    kinds = %i[axiom definition theorem opaque quotient inductive constructor recursor]
    kinds.each_with_index do |kind, index|
      name = "ExportKind#{index}"
      job = base.async_environment(module_mode: true).add_const_async(:axiom, name: name, exported_kind: kind)
      assert_equal kind, job.main_env.set_exporting(true).find_async(name).kind
    end
    assert_raises(MiniLean::Error) do
      base.async_environment.add_const_async(:axiom, name: "BadKind", exported_kind: :unknown)
    end
  end

  def test_mutable_inputs_cannot_change_saved_state
    data = { labels: [String.new("x")] }
    ext = MiniLean::EnvExtension.new(data, track_gen: true)
    base = MiniLean::Checker.new(extensions: [ext])
    data[:labels].first << "y"
    child = ext.set_state(base, data)
    data[:labels].clear
    assert_equal ["x"], ext.get_state(base)[:labels]
    assert_equal ["xy"], ext.get_state(child)[:labels]
    assert_raises(FrozenError) { ext.get_state(child)[:labels].clear }
    assert_raises(RuntimeError) { ext.modify_state(child) { raise "failed" } }
    assert_equal 1, child.tracked_gen
  end
end
