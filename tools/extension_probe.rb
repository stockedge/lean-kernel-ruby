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
      out.lines.grep(/^(EXT|ASYNC) /).map(&:strip)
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

  def compare
    expected = official_rows
    actual = ruby_rows + async_rows
    abort "extension mismatch: #{expected - actual} vs #{actual - expected}" unless expected == actual
    puts actual
  end
end

ExtensionProbe.compare if $PROGRAM_NAME == __FILE__
