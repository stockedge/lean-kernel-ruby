# frozen_string_literal: true

require "open3"
require "tmpdir"
require "json"
require_relative "../lib/checker"

module ExtensionProbe
  module_function

  # 初期化処理は import 時に走るので、登録側だけ先にコンパイルする。
  def official_rows
    Dir.mktmpdir("extensions") do |dir|
      object = File.join(dir, "ExtensionSetup.olean")
      log, status = Open3.capture2e("lean", "-R", "tools", "-o", object, "tools/ExtensionSetup.lean")
      abort log unless status.success?
      path = [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR)
      out, status = Open3.capture2e({ "LEAN_PATH" => path }, "lean", "tools/Extensions.lean")
      abort out unless status.success?
      views, status = Open3.capture2e("lean", "tools/Visibility.lean")
      abort views unless status.success?
      (out + views).lines.grep(/^(EXT|ASYNC|STAGE|MULTI|VIEW) /).map(&:strip)
    end
  end

  def ruby_rows
    a = MiniLean::EnvExtension.new(0, track_gen: true)
    b = MiniLean::EnvExtension.new(10, mode: :local, track_gen: true)
    scratch = MiniLean::EnvExtension.new(0)
    shared = MiniLean::EnvExtension.new(5, mode: :sync)
    base = MiniLean::Checker.new(extensions: [a, b, scratch, shared])
    first = a.modify_state(base) { |n| n + 1 }
    same = a.set_state(first, 1)
    temp = scratch.set_state(same, 9)
    quiet = b.modify_state(temp, bump_gen: false) { |n| n + 2 }
    synced = shared.set_state(quiet, 30)
    branch = b.set_state(synced, 15)
    added = branch.add_decl_core(:axiom, name: "TestType", type: branch.sort(1))
    sibling = b.set_state(first, 20)

    { base: base, first: first, same: same, scratch: temp, quiet: quiet, synced: synced,
      branch: branch, added: added, restored: first, sibling: sibling, baseAgain: base }.map do |label, env|
      checked = env.to_kernel_env
      values = [a.get_state(env), b.get_state(env), scratch.get_state(env)]
      gens = [a.get_gen(env), b.get_gen(env), env.tracked_gen, checked.tracked_gen]
      states = [shared.get_state(env), shared.get_state(checked), a.get_state(checked)]
      "EXT #{label} #{JSON.generate(values + gens + states)}"
    end
  end

  def async_rows
    local = MiniLean::EnvExtension.new(10, mode: :local, track_gen: true)
    shared = MiniLean::EnvExtension.new(5, mode: :sync)
    main_view = MiniLean::EnvExtension.new(0, mode: :async_main)
    worker_view = MiniLean::EnvExtension.new(0, mode: :async_worker)
    base = MiniLean::Checker.new(extensions: [local, shared, main_view, worker_view])
    worker = nil
    job = base.add_decl_async(:axiom, name: "Job", type: base.sort(1)) do |env|
      env = local.set_state(env, 99)
      env = shared.modify_state(env) { |n| n + 7 }
      worker = worker_view.set_state(env, 23, async_decl: "Job")
    end
    joined = job.value
    main = main_view.set_state(joined, 42, async_decl: "Job")
    updated = shared.modify_state(main) { |n| n * 2 }
    { joined: joined, updated: updated, worker: worker }.map do |label, env|
      values = [local.get_state(env), env.tracked_gen, shared.get_state(env),
                shared.get_state(env, mode: :local), main_view.get_state(env, async_decl: "Job"),
                worker_view.get_state(env, async_decl: "Job"), main_view.get_state(env, mode: :sync),
                worker_view.get_state(env, mode: :sync)]
      "ASYNC #{label} #{JSON.generate(values)}"
    end
  end

  def rejected?
    yield
    false
  rescue MiniLean::Error
    true
  end

  def declaration_rows
    base = MiniLean::Checker.new
    job = base.begin_async_declaration(:definition, name: "Example")
    ty = base.sort(2)
    value = base.sort(1)
    pending = job.find_async("Example")
    rows = ["STAGE name #{!pending.nil?} #{base.contains_constant?("Example")}"]
    bad_name = rejected? { job.commit_signature(name: "Other", type: ty) }
    rows << "STAGE wrongName #{bad_name}"
    job.commit_signature(name: "Example", type: ty)
    rows << "STAGE signature #{pending.signature.type == ty}"
    candidates = {
      kind: [:axiom, { type: ty }],
      levels: [:definition, { type: ty, value: value, levels: [:u] }],
      type: [:definition, { type: value, value: base.sort(0) }]
    }
    candidates.each do |label, (kind, data)|
      candidate = job.worker.add_decl_core(kind, name: job.name, **data)
      rows << "STAGE #{label} #{rejected? { job.commit_const(candidate) }}"
    end
    done = job.worker.add_decl_core(:definition, name: job.name, type: ty, value: value, hint: :opaque)
    job.commit_const(done)
    rows << "STAGE body #{pending.constant_info.value == value}"
    job.commit_check_env(done)
    rows << "STAGE checked #{job.value.to_kernel_env.contains_constant?(job.name)}"
    rows
  end

  def multiple_rows
    base = MiniLean::Checker.new
    gate = Queue.new
    first = base.async_environment.add_decl_async(:axiom, name: "A", type: base.sort(1)) do |worker|
      gate.pop
      worker
    end
    second = first.add_decl_async(:definition, name: "B", type: base.sort(1), value: base.const("A"))
    names = %w[A B C].map { |name| second.contains_constant?(name) }
    older = %w[A B].map { |name| first.contains_constant?(name) }
    pending = second.find_async("B")
    early = pending.signature.type == base.sort(1) && !second.find_async("A").ready?(:checked)
    gate << true
    value = second.to_kernel_env.kernel_whnf(base.const("B"))
    ["MULTI names #{names.join(' ')}", "MULTI older #{older.join(' ')}", "MULTI early #{early}",
     "MULTI body #{pending.constant_info.value == base.const('A')} #{value == base.const('A')}"]
  ensure
    gate&.close
  end

  def describe(env, name)
    info = env.find_constant(name)
    return "missing" unless info
    return "unsafe" if info.kind == :axiom && info.safety == :unsafe
    info.kind.to_s
  end

  def visibility_rows
    gate = Queue.new
    base = MiniLean::Checker.new
    base.inductive({ "True" => [base.sort(0), { "True.intro" => base.const("True") }] })
    env = base.async_environment(module_mode: true)
    env = env.add_decl_async(:axiom, name: "Hidden", type: base.sort(1), exported_kind: nil)
    rows = ["VIEW hidden #{env.contains_constant?('Hidden')} #{env.set_exporting(true).contains_constant?('Hidden')}"]
    proof = env.add_decl_async(:theorem, name: "Fact", type: base.const("True"),
                               value: base.const("True.intro"), exported_kind: :axiom) do |worker|
      gate.pop
      worker
    end
    exported = proof.set_exporting(true)
    rows << "VIEW early #{describe(exported, 'Fact')} #{describe(exported, 'Hidden')}"
    gate << true
    internal = exported.set_exporting(false)
    rows << "VIEW private #{describe(internal, 'Fact')} #{describe(internal, 'Hidden')}"
    rows << "VIEW public #{describe(exported, 'Fact')} #{describe(exported, 'Hidden')}"
    kernel = exported.to_kernel_env
    rows << "VIEW kernel #{kernel.contains_constant?('Hidden')} #{kernel.contains_constant?('Fact')}"
    %i[safe unsafe partial].each do |safety|
      job = internal.add_decl_async(:definition, name: "Alias", type: base.sort(2),
                                    value: base.sort(1), safety: safety, exported_kind: :axiom)
      rows << "VIEW alias-#{safety} #{describe(job, 'Alias')} #{describe(job.set_exporting(true), 'Alias')}"
    end
    partial = internal.add_decl_async(:definition, name: "PartialDecl", type: base.sort(2),
                                      value: base.sort(1), safety: :partial, exported_kind: :axiom)
    rows << "VIEW addDecl-partial #{describe(partial, 'PartialDecl')} #{describe(partial.set_exporting(true), 'PartialDecl')}"

    # 低水準 API は公開側だけ別の ConstantInfo 種別にできる。
    low = internal.add_const_async(:axiom, name: "LowLevelExport", exported_kind: :definition)
    low_type = base.sort(1)
    low.commit_signature(name: "LowLevelExport", type: low_type)
    private_kind = low.main_env.find_async("LowLevelExport").kind
    public_kind = low.main_env.set_exporting(true).find_async("LowLevelExport").kind
    private_env = low.async_env.add_decl_core(:axiom, name: "LowLevelExport", type: low_type)
    private_info = private_env.find_constant("LowLevelExport")
    exported_info = MiniLean::Environment::ConstantInfo.new(
      name: "LowLevelExport", kind: :definition, levels: [], type: low_type,
      value: base.sort(0), safety: :safe, details: { hint: :opaque }
    )
    bad_export_info = MiniLean::Environment::ConstantInfo.new(
      name: "LowLevelExport", kind: :definition, levels: [], type: base.sort(0),
      value: base.sort(0), safety: :safe, details: { hint: :opaque }
    )
    rejected_bad_export = rejected? do
      low.commit_const(private_env, info: private_info, exported_info: bad_export_info)
    end
    low.commit_const(private_env, info: private_info, exported_info: exported_info)
    private_published = low.main_env.find_constant("LowLevelExport")
    public_published = low.main_env.set_exporting(true).find_constant("LowLevelExport")
    low.commit_check_env(private_env)
    kernel_info = low.main_env.to_kernel_env.find_constant("LowLevelExport")
    duplicate_rejected = rejected? do
      low.commit_const(private_env, info: private_info, exported_info: exported_info)
    end
    rows << "VIEW low-level #{rejected_bad_export} #{duplicate_rejected} #{private_kind == :axiom} #{public_kind == :definition} #{private_published.kind == :axiom} #{public_published.kind == :definition} #{kernel_info.kind == :axiom}"

    %i[axiom definition theorem opaque quotient inductive constructor recursor].each_with_index do |kind, index|
      low_name = "LowKind#{index}"
      probe = internal.add_const_async(:axiom, name: low_name, exported_kind: kind)
      probe_env = probe.async_env.add_decl_core(:axiom, name: low_name, type: base.sort(1))
      probe_info = probe_env.find_constant(low_name)
      probe.commit_const(probe_env, info: probe_info, exported_info: probe_info)
      probe.commit_check_env(probe_env)
    end
    rows << "VIEW low-kinds true"
    hidden = internal.add_const_async(:axiom, name: "LowHidden", exported_kind: nil)
    hidden.commit_signature(name: "LowHidden", type: base.sort(1))
    hidden_env = hidden.async_env.add_decl_core(:axiom, name: "LowHidden", type: base.sort(1))
    hidden.commit_check_env(hidden_env)
    rows << "VIEW low-hidden #{hidden.main_env.contains_constant?('LowHidden')} #{hidden.main_env.set_exporting(true).contains_constant?('LowHidden')} #{!hidden.main_env.to_kernel_env.find_constant('LowHidden').nil?}"

    rows << "VIEW plain #{base.async_environment.set_exporting(true).exporting?}"
    rows
  ensure
    gate&.close
  end

  def compare
    expected = official_rows
    actual = ruby_rows + async_rows + declaration_rows + multiple_rows + visibility_rows
    abort "extension mismatch: #{expected - actual} vs #{actual - expected}" unless expected == actual
    puts actual
  end
end

ExtensionProbe.compare if $PROGRAM_NAME == __FILE__
