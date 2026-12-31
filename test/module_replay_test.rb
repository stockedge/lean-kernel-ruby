# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "open3"
require "rbconfig"
require "fileutils"
require_relative "../tools/module_replay"

class ModuleReplayTest < Minitest::Test
  def test_root_shards_are_deterministic_balanced_and_disjoint
    names = %w[E B D A C F G]
    shards = (1..3).map { |index| ModuleReplay.root_shard(names, index, 3) }

    assert_equal [%w[A B], %w[C D], %w[E F G]], shards
    assert_equal names.sort, shards.flatten.sort
    assert_equal names.size, shards.flatten.uniq.size
    assert_equal [], ModuleReplay.root_shard(%w[A B], 3, 4)
    assert_raises(ArgumentError) { ModuleReplay.root_shard(names, 0, 3) }
    assert_raises(ArgumentError) { ModuleReplay.root_shard(names, 1, 0) }
  end

  def test_audited_dependency_closure_models_inductive_generated_results
    inductive = { "name" => "Tiny", "kind" => "inductive", "group" => ["Tiny"],
                  "ctors" => ["Tiny.mk"], "deps" => [] }
    constructor = { "name" => "Tiny.mk", "kind" => "constructor", "group" => ["Tiny"], "deps" => ["Tiny"] }

    assert_equal ["Tiny"], ModuleReplay.replay_closure_names([inductive, constructor], ["Tiny"])
    assert_equal %w[Tiny Tiny.mk], ModuleReplay.replay_closure_names([inductive, constructor], ["Tiny.mk"])
  end

  def test_shard_outcome_validation_matches_kind_and_safety_details
    assert ModuleReplay.validate_shard_outcome!({ "name" => "Nat", "kind" => "inductive" }, ["checked"])
    error = assert_raises(RuntimeError) do
      ModuleReplay.validate_shard_outcome!({ "name" => "Nat", "kind" => "inductive" }, ["primitive"])
    end
    assert_includes error.message, "Nat"
    assert_includes error.message, "expected [\"checked\"]"

    partial = { "name" => "partialDef", "kind" => "definition", "partial" => true }
    unsafe = { "name" => "unsafeDef", "kind" => "definition", "unsafe" => true }
    unsafe_axiom = { "name" => "unsafeAx", "kind" => "axiom", "unsafe" => true }
    assert ModuleReplay.validate_shard_outcome!(partial, ["checked", "partial"])
    assert ModuleReplay.validate_shard_outcome!(unsafe, ["checked", "unsafe"])
    assert ModuleReplay.validate_shard_outcome!(unsafe_axiom, ["assumed", "unsafe"])
    assert_raises(RuntimeError) { ModuleReplay.validate_shard_outcome!(partial, ["checked"]) }
    assert_raises(RuntimeError) { ModuleReplay.validate_shard_outcome!(unsafe, ["checked", "unsafe", "extra"]) }
    assert_raises(RuntimeError) { ModuleReplay.validate_shard_outcome!(unsafe_axiom, ["assumed", "unsafe", "extra"]) }

    assert ModuleReplay.validate_replay_outcome!(partial, ["checked", "partial"], allow_failures: true)
    assert ModuleReplay.validate_replay_outcome!(partial, ["checked", :partial], allow_failures: true)
    assert ModuleReplay.validate_replay_outcome!(unsafe_axiom, ["assumed", "unsafe"], allow_failures: true)
    failure = { "name" => "bad", "kind" => "theorem" }
    assert ModuleReplay.validate_replay_outcome!(failure, ["failed", "missing body"], allow_failures: true)
    assert ModuleReplay.validate_replay_outcome!(failure, ["blocked", "bad", "failed"], allow_failures: true)
    assert_raises(RuntimeError) do
      ModuleReplay.validate_replay_outcome!(failure, ["failed", "missing body", "extra"], allow_failures: true)
    end
    assert_raises(RuntimeError) do
      ModuleReplay.validate_replay_outcome!(failure, ["blocked", "bad", "failed", "extra"], allow_failures: true)
    end
    assert_raises(RuntimeError) do
      ModuleReplay.validate_replay_outcome!(failure, ["blocked", "bad", "checked"], allow_failures: true)
    end
  end

  def test_root_shard_checks_cross_partition_dependencies_and_never_claims_full_coverage
    target = "Init.ShardFixture#{Process.pid}#{object_id}"
    common = { "nodes" => [], "unsafe" => false, "partial" => false,
               "details" => {}, "visibility" => "full", "origin" => 0, "importedOrigin" => 0 }
    entries = [
      [target, row("A", "theorem", sort(0), sort(0)).merge(common)],
      [target, row("B", "theorem", sort(0), ["const", "A", []], ["A"]).merge(common)]
    ]
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      header = <<~HEADER
        MODULES #{JSON.generate([target])}
        ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
        EFFECTIVE #{JSON.generate([[target, [true, false]]])}
        IMODULES #{JSON.generate([target])}
        EDGES #{JSON.generate([target, []])}
        SURFACE #{JSON.generate([target, [["A", "full"], ["B", "full"]]])}
        EXPORTED 2
      HEADER
      File.write(path, entries.map { |pair| JSON.generate(pair) }.join("\n") + "\n")
      ModuleExport.save_header(path, header)

      project = File.expand_path("..", __dir__)
      output_dir = File.join(project, "tmp", "replay-existing", target)
      begin
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(project, "tools", "module_replay.rb"),
          "--from-export=#{path}", "--steps=2000000", "--root-shard=2/2", target,
          chdir: project
        )
        refute status.success?, "#{stdout}\n#{stderr}"
        assert File.file?(File.join(output_dir, "selected-shard-0002-of-0002.json")), "#{stdout}\n#{stderr}"
        result = JSON.parse(File.read(File.join(output_dir, "selected-shard-0002-of-0002.json")))
        assert_equal "failed", result.fetch("A").first
        assert_equal "blocked", result.fetch("B").first
        coverage = JSON.parse(File.read(File.join(output_dir, "selected-shard-0002-of-0002.coverage.json")))
        assert_equal 2, coverage.fetch("recordVersion")
        assert_equal "leanprover/lean4:v4.37.1", coverage.fetch("leanToolchain")
        assert_equal 2_000_000, coverage.fetch("stepLimit")
        assert_equal [], coverage.fetch("coverage").fetch("checkedRoots")
        refute coverage.fetch("coverage").fetch("dependencyClosureChecked")
        refute coverage.fetch("coverage").fetch("partitionComplete")
        refute coverage.fetch("coverage").fetch("complete")
        assert_equal %w[A B], coverage.fetch("coverage").fetch("invalidOutcomes").sort

        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(project, "tools", "module_replay.rb"),
          "--from-export=#{path}", "--steps=2000000", "--only=B", target,
          chdir: project
        )
        refute status.success?, "#{stdout}\n#{stderr}"
        selected = JSON.parse(File.read(File.join(output_dir, "selected.json")))
        expected_closure = ModuleReplay.replay_closure_names(ModuleReplay.merge_modules(entries), ["B"])
        assert_equal expected_closure, selected.keys.sort
        assert_equal ["failed", "expected proposition"], selected.fetch("A")
        assert_equal ["blocked", "A", "failed"], selected.fetch("B")
      ensure
        FileUtils.remove_entry(output_dir) if Dir.exist?(output_dir)
      end
    end
  end

  def test_shard_audit_accepts_complete_set_and_rejects_missing_or_tampered_partition
    target = "Init.AuditFixture#{Process.pid}#{object_id}"
    names = %w[A B]
    entries = names.map do |name|
      [target, row(name, "axiom", sort(1)).merge(
        "nodes" => [], "unsafe" => false, "partial" => false, "details" => {},
        "visibility" => "axiom", "origin" => 0, "importedOrigin" => 0
      )]
    end
    Dir.mktmpdir do |directory|
      export = File.join(directory, "modules.jsonl")
      header = <<~HEADER
        MODULES #{JSON.generate([target])}
        ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
        EFFECTIVE #{JSON.generate([[target, [true, false]]])}
        IMODULES #{JSON.generate([target])}
        EDGES #{JSON.generate([target, []])}
        SURFACE #{JSON.generate([target, names.map { |name| [name, "axiom"] }])}
        EXPORTED 2
      HEADER
      File.write(export, entries.map { |pair| JSON.generate(pair) }.join("\n") + "\n")
      ModuleExport.save_header(export, header)

      project = File.expand_path("..", __dir__)
      output_dir = File.join(project, "tmp", "replay-existing", target)
      coverage_paths = (1..2).map do |index|
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(project, "tools", "module_replay.rb"),
          "--from-export=#{export}", "--steps=2000000", "--root-shard=#{index}/2", target,
          chdir: project
        )
        assert status.success?, "#{stdout}\n#{stderr}"
        File.join(output_dir, format("selected-shard-%04d-of-0002.coverage.json", index))
      end
      audit_script = File.join(project, "tools", "audit_replay_shards.rb")
      base_args = [RbConfig.ruby, audit_script, "--from-export=#{export}", "--target=#{target}"]
      audit_args = [*base_args, *coverage_paths.map { |path| "--coverage=#{path}" }]
      stdout, stderr, status = Open3.capture3(*audit_args, chdir: project)
      assert status.success?, "#{stdout}\n#{stderr}"
      audit = JSON.parse(stdout)
      assert_equal true, audit.fetch("rootCoverageComplete")
      assert_equal 2, audit.fetch("rootCount")
      assert_equal false, audit.fetch("fullMonolithicChecks").fetch("performed")
      assert_equal false, audit.fetch("fullMonolithicChecks").fetch("ruleAudit")
      assert_equal false, audit.fetch("fullMonolithicChecks").fetch("originAudit")
      assert_equal false, audit.fetch("fullMonolithicChecks").fetch("visibilityAudit")

      stdout, stderr, status = Open3.capture3(*base_args, "--coverage=#{coverage_paths.first}", chdir: project)
      refute status.success?
      assert_includes stderr, "incomplete shard set"

      coverage = JSON.parse(File.read(coverage_paths.first))
      result_path = File.join(output_dir, coverage.fetch("resultFile"))
      result = JSON.parse(File.read(result_path))
      result.fetch("A")[0] = "checked"
      File.write(result_path, JSON.pretty_generate(result))
      coverage["resultSha256"] = Digest::SHA256.file(result_path).hexdigest
      File.write(coverage_paths.first, JSON.pretty_generate(coverage))
      stdout, stderr, status = Open3.capture3(*audit_args, chdir: project)
      refute status.success?
      assert_includes stderr, "shard outcome mismatch for A"

      result.fetch("A")[0] = "assumed"
      File.write(result_path, JSON.pretty_generate(result))
      coverage["resultSha256"] = Digest::SHA256.file(result_path).hexdigest
      File.write(coverage_paths.first, JSON.pretty_generate(coverage))
      coverage = JSON.parse(File.read(coverage_paths.last))
      result_path = File.join(output_dir, coverage.fetch("resultFile"))
      File.open(result_path, "a") { |file| file.write(" ") }
      stdout, stderr, status = Open3.capture3(*audit_args, chdir: project)
      refute status.success?
      assert_includes stderr, "shard result digest mismatch"
    ensure
      FileUtils.remove_entry(output_dir) if Dir.exist?(output_dir)
    end
  end

  include MiniLean::Terms

  def test_replay_targets_are_single_library_module_names
    %w[Init Init.Prelude Std Std.Data.HashMap.Basic Lean Lean.Expr Lean.Data.Name].each do |name|
      assert_match ModuleReplay::TARGET, name
    end
    ["Std.", "Std..Data", "Std/../Init", "Std\nimport Lean", "StdExtra",
     "LeanExtra", "Lean..Expr", "Lean.Expr\nimport Std"].each do |name|
      assert_raises(ArgumentError) { ModuleReplay.export(name) }
    end
  end

  def row(name, kind, type, body = nil, deps = [])
    { "name" => name, "kind" => kind, "levels" => [], "type" => type,
      "body" => body, "deps" => deps, "hint" => 0 }
  end

  def test_private_proof_does_not_replace_the_public_proof_or_binder
    type = pi(sort(0), pi(var(0), pi(var(1), var(2))), name: "P")
    proof = lam(sort(0), lam(var(0), lam(var(1), var(1))))
    public_row = row("shared", "theorem", type, proof).merge("visibility" => "full")
    other_type = pi(sort(0), type[2], name: "Q", info: :implicit)
    other_proof = lam(sort(0), lam(var(0), lam(var(1), var(0))))
    private_row = row("shared", "theorem", other_type, other_proof).merge("visibility" => "hidden")
    rows = [["First", public_row], ["Second", private_row]]
    replay = ModuleReplay.new(ModuleReplay.merge_modules(rows), module_names: %w[First Second],
                              origins: { "shared" => 0 })
    assert_equal ["checked"], replay.run.fetch("shared")
    env = replay.checker
    assert_equal "First", env.module_name_for("shared")
    assert_equal other_proof, env.find_constant("shared").value
    assert_equal proof, env.find_exported_constant("shared").value
    assert_equal type, env.find_exported_constant("shared").type
    assert_equal other_type, env.find_constant("shared").type
  end

  def test_public_axiom_does_not_expose_a_private_theorem
    type = pi(sort(0), pi(var(0), var(1)))
    proof = lam(sort(0), lam(var(0), var(0)))
    public_row = row("t", "axiom", type).merge("visibility" => "full")
    private_row = row("t", "theorem", type, proof).merge("visibility" => "hidden")
    rows = [["A", public_row], ["B", private_row]]
    [rows, rows.reverse].each do |order|
      replay = ModuleReplay.new(ModuleReplay.merge_modules(order), module_names: order.map(&:first),
                                origins: { "t" => 0 })
      assert_equal ["checked"], replay.run.fetch("t")
      assert_equal proof, replay.checker.find_constant("t").value
      exported = replay.checker.find_exported_constant("t")
      assert_equal :axiom, exported.kind
      assert_nil exported.value
    end
  end

  def test_module_exports_keep_the_checked_body_private
    metadata = { "unsafe" => false, "partial" => false, "details" => {} }
    hidden = row("A", "axiom", sort(1)).merge(metadata, "visibility" => "hidden")
    alias_row = row("B", "definition", sort(1), const("A"), ["A"])
                .merge(metadata, "group" => ["B"], "visibility" => "axiom")
    rows = [["Sample", hidden], ["Sample", alias_row]]
    exported = ModuleExport.new(rows, 'MODULES ["Sample"]')
    branch = ModuleReplay.from_export(exported).checked_branch(roots: ["B"], allowed_axioms: ["A"])
    assert_equal({ "hidden" => 1, "axiom" => 1 }, branch.verify_exports)
    inside = branch.checker.async_environment(module_mode: true)
    outside = inside.set_exporting(true)
    assert_nil outside.find_async("A")
    assert_equal :axiom, outside.find_async("B").kind
    assert_equal :definition, inside.find_async("B").kind
    assert_equal const("A"), outside.to_kernel_env.kernel_whnf(const("B"))
    assert_equal "Sample", outside.to_kernel_env.module_name_for("A")
    assert_raises(MiniLean::Error) { outside.add_decl_async(:axiom, name: "A", type: sort(1)) }
  end

  def test_import_rebuilds_indices_in_the_consumers_module_order
    entry = row("A", "axiom", sort(1)).merge("unsafe" => false, "partial" => false, "details" => {},
      "visibility" => "axiom", "internal" => "axiom", "origin" => 2, "importedOrigin" => 0)
    header = <<~DATA
      MODULES ["Helper","Other","Source"]
      CODEGEN ["Helper","extra",0,false]
      CODEGEN ["Helper","absent",0,false]
      ROOTS [["Source",[true,false]],["Other",[false,false]]]
      EFFECTIVE [["Source",[true,false]],["Other",[false,false]]]
      IMODULES ["Source","Other"]
      IEXTRA ["extra",1,1]
      IEXTRA ["privateFn",0,0]
      EDGES ["Source",[]]
      EDGES ["Other",[]]
      SURFACE ["Source",[["A","axiom"]]]
      SURFACE ["Other",[]]
    DATA
    hidden = entry.merge("name" => "privateFn", "visibility" => "hidden", "internal" => "hidden")
    rows = ModuleExport.new([["Source", entry], ["Source", hidden]], header)
    replay = ModuleReplay.from_export(rows).checked_branch(roots: %w[A privateFn], allowed_axioms: %w[A privateFn])
    replay.verify_exports
    imported = replay.imported_environment
    assert_equal %w[Source Other], imported.module_names
    assert_equal 0, imported.module_index_for("A")
    assert_equal "Other", imported.module_name_for("extra")
    assert_equal "Source", imported.module_name_for("privateFn")
    assert_nil imported.find_constant("privateFn")
    assert_nil imported.module_index_for("absent")
    assert_equal 2, replay.checker.module_index_for("A")
    assert_equal "Helper", replay.checker.module_name_for("extra")
    refute imported.contains_constant?("extra")
  end

  def test_imported_kernel_cannot_unfold_a_definition_imported_as_an_axiom
    metadata = { "unsafe" => false, "partial" => false, "details" => {} }
    a = row("A", "axiom", sort(1)).merge(metadata, "visibility" => "hidden", "internal" => "axiom")
    b = row("B", "definition", sort(1), const("A"), ["A"])
        .merge(metadata, "group" => ["B"], "visibility" => "axiom", "internal" => "axiom")
    x = row("x", "axiom", const("A"), nil, ["A"])
        .merge(metadata, "visibility" => "hidden", "internal" => "hidden")
    rows = ModuleExport.new([a, b, x].map { |entry| ["Sample", entry] }, 'MODULES ["Sample"]')
    replay = ModuleReplay.from_export(rows).checked_branch(roots: %w[B x], allowed_axioms: %w[A x])
    replay.verify_exports
    imported = replay.imported_environment
    refute imported.contains_constant?("x")
    assert_nil imported.module_name_for("x")
    assert_raises(MiniLean::Error) { imported.infer(const("x")) }
    assert_equal const("B"), imported.kernel_whnf(const("B"))
    refute imported.kernel_is_def_eq?(const("B"), const("A"))
    imported.declare("y", const("A"))
    assert_raises(MiniLean::Error) { imported.declare("z", const("B"), const("y")) }
    assert_equal const("A"), replay.checker.kernel_whnf(const("B"))
    assert replay.checker.contains_constant?("x")
    refute replay.checker.contains_constant?("y")
    b["internal"] = "full"
    all = ModuleReplay.from_export(rows).checked_branch(roots: %w[B x], allowed_axioms: %w[A x])
    kernel = all.imported_environment
    assert kernel.kernel_is_def_eq?(const("B"), const("A"))
    kernel.declare("y", const("A"))
    kernel.declare("z", const("B"), const("y"))
    assert_equal :axiom, kernel.find_exported_constant("B").kind
  end

  def test_visibility_belongs_to_one_branch
    parent = MiniLean::Checker.new(module_names: ["Sample"])
    parent.declare("X", sort(1))
    child = parent.dup
    child.record_module_origin("X", 0, visibility: :hidden)
    assert parent.exported_constant?("X")
    refute child.exported_constant?("X")
    assert_raises(MiniLean::Error) { child.record_module_origin("X", 0, visibility: :full) }
    assert_raises(MiniLean::Error) { parent.record_module_origin("X", 0, visibility: :unknown) }
  end

  def test_checked_branch_reuses_dependencies_without_leaking_changes
    metadata = { "unsafe" => false, "partial" => false, "details" => {} }
    base = row("A", "axiom", sort(1)).merge(metadata)
    good = row("B", "definition", sort(1), const("A"), ["A"]).merge(metadata, "group" => ["B"])
    bad = row("C", "definition", sort(1), sort(1), ["B"]).merge(metadata, "group" => ["C"])
    rows = [base, good, bad].map { |entry| ["Sample", entry] }
    source = ModuleReplay.from_export(rows)
    parent = source.checked_branch(roots: ["A"], allowed_axioms: ["A"])
    assert_empty source.checker.constant_names
    assert_raises(RuntimeError) { parent.checked_branch(roots: ["B"]) }
    assert_raises(RuntimeError) { parent.checked_branch(roots: ["C"], allowed_axioms: ["A"]) }
    visited = []
    child = parent.checked_branch(roots: ["B"], allowed_axioms: ["A"]) do |_, _, name, _|
      visited << name
    end
    assert_equal ["B"], visited
    assert_equal ["A"], parent.checker.constant_names
    assert_equal %w[A B], child.checker.constant_names.sort
    assert_equal const("A"), child.checker.kernel_whnf(const("B"))
  end

  def test_constant_enumeration_keeps_auxiliary_names_out_and_returns_copies
    k = MiniLean::Checker.new(module_names: ["Sample"])
    k.declare("Local", sort(1))
    k.polymorphic("Family", [:u], sort(:u))
    k.record_extra_origin("Local._boxed", 0)
    refute k.quotient_initialized?
    child = k.extend_environment { |branch| branch.declare("Quot", sort(1)) }
    refute child.quotient_initialized?
    assert_equal %w[Family Local], k.constant_names.sort
    assert_equal %w[Family Local Quot], child.constant_names.sort
    child.each_constant do |name, info|
      assert_equal name, info.name
      info.type.clear
    end
    assert_equal sort(1), child.kernel_check(const("Local"))
    assert_equal sort(2), child.kernel_check(const("Family", 2))
  end

  def test_checked_environment_requires_explicit_permission_for_transitive_axioms
    metadata = { "unsafe" => false, "partial" => false, "details" => {} }
    base = row("A", "axiom", sort(1)).merge(metadata)
    alias_type = row("B", "definition", sort(1), const("A"), ["A"]).merge(metadata, "group" => ["B"])
    unrelated = row("Unused", "axiom", sort(1)).merge(metadata)
    rows = [base, alias_type, unrelated].map { |entry| ["Sample", entry] }
    error = assert_raises(RuntimeError) { ModuleReplay.checked_environment(rows, roots: ["B"]) }
    assert_equal "unexpected axiom: A", error.message
    k = ModuleReplay.checked_environment(rows, roots: ["B"], allowed_axioms: ["A"])
    assert_equal const("A"), k.kernel_whnf(const("B"))
    assert_nil k.find_constant("Unused")
  end

  def test_checked_environment_rejects_missing_dependencies_and_invalid_proofs
    missing = row("B", "definition", sort(1), const("A"), ["A"])
    invalid = row("B", "theorem", sort(0))
    [missing, invalid].each do |entry|
      assert_raises(RuntimeError) do
        ModuleReplay.checked_environment([["Sample", entry]], roots: ["B"])
      end
    end
  end

  def test_export_preserves_module_indices_and_distinguishes_auxiliary_names
    metadata = { "unsafe" => false, "partial" => false, "details" => {}, "nodes" => [] }
    base = row("A", "axiom", sort(1)).merge(metadata, "origin" => 0)
    unused = row("Unused", "axiom", sort(1)).merge(metadata, "origin" => 1)
    rows = [["Later", base], ["Later", unused]]
    header = <<~TEXT
      MODULES ["Earlier","Later"]
      EXTRA ["Earlier","A"]
      CODEGEN ["Later","A._boxed",1,false]
      EXPORTED 2
    TEXT
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      File.write(path, rows.map { |pair| JSON.generate(pair) }.join("\n"))
      ModuleExport.save_header(path, header)
      [ModuleExport.new(rows, header), ModuleExport.read(path)].each do |export|
        k = ModuleReplay.checked_environment(export, roots: ["A"], allowed_axioms: ["A"])
        assert_equal "Earlier", k.module_name_for("A")
        assert_equal 0, k.module_index_for("A")
        assert_equal "Later", k.module_name_for("A._boxed")
        refute k.contains_constant?("A._boxed")
        assert_nil k.module_name_for("Unused")
      end
      File.write(path, "changed")
      assert_raises(RuntimeError) { ModuleExport.read(path) }
    end
  end

  def test_existing_export_read_is_read_only_and_checks_target_header
    target = "Init.Sample#{Process.pid}#{object_id}"
    entry = row("A", "axiom", sort(1)).merge(
      "nodes" => [], "unsafe" => false, "partial" => false, "details" => {},
      "visibility" => "axiom", "origin" => 0, "importedOrigin" => 0
    )
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      header = <<~HEADER
        MODULES #{JSON.generate([target, "Init.Dependency"])}
        ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
        EFFECTIVE #{JSON.generate([[target, [true, false]]])}
        IMODULES #{JSON.generate([target])}
        EDGES #{JSON.generate([target, []])}
        SURFACE #{JSON.generate([target, [["A", "axiom"]]])}
        EXPORTED 1
      HEADER
      File.write(path, JSON.generate([target, entry]) + "\n")
      ModuleExport.save_header(path, header)
      artifact = File.binread(path)
      saved_header = File.binread("#{path}.header")

      rows = ModuleReplay.read_existing_export(path, target: target)
      replay = ModuleReplay.from_export(rows, steps: 2_000_000)
      assert_equal ["assumed"], replay.run(roots: ["A"], compare_metadata: true).fetch("A")
      assert_equal({ "axiom" => 1 }, replay.verify_exports)
      assert_equal target, replay.checker.module_name_for("A")
      assert_equal artifact, File.binread(path)
      assert_equal saved_header, File.binread("#{path}.header")

      error = assert_raises(RuntimeError) do
        ModuleReplay.read_existing_export(path, target: "Init.Other")
      end
      assert_equal "target is absent from export module list: Init.Other", error.message
      error = assert_raises(RuntimeError) do
        ModuleReplay.read_existing_export(path, target: "Init.Dependency")
      end
      assert_equal "target is absent from export ROOTS: Init.Dependency", error.message
      assert_raises(ArgumentError) do
        ModuleReplay.read_existing_export(path, target: "../Other")
      end

      project = File.expand_path("..", __dir__)
      output_dir = File.join(project, "tmp", "replay-existing", target)
      refute Dir.exist?(output_dir)
      begin
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(project, "tools", "module_replay.rb"),
          "--from-export=#{path}", "--steps=2000000", "--only=A", target,
          chdir: project
        )
        assert status.success?, "#{stdout}\n#{stderr}"
        assert_includes stdout, "PARTIAL 1 selected declarations and dependencies"
        assert_includes stdout, "assumed"
        assert_equal artifact, File.binread(path)
        assert_equal saved_header, File.binread("#{path}.header")
      ensure
        FileUtils.remove_entry(output_dir) if Dir.exist?(output_dir)
      end
    end
  end

  def test_from_export_all_replays_every_exported_declaration
    target = "Init.FullFixture#{Process.pid}#{object_id}"
    names = %w[Classical.choice Quot.lcInv Quot.sound isScalarObj lcAny lcCast lcErased lcProof
               lcUnreachable lcVoid sorryAx]
    entries = names.map do |name|
      [target, row(name, "axiom", sort(1)).merge(
        "nodes" => [], "unsafe" => false, "partial" => false, "details" => {},
        "visibility" => "axiom", "origin" => 0, "importedOrigin" => 0
      )]
    end
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      header = <<~HEADER
        MODULES #{JSON.generate([target])}
        ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
        EFFECTIVE #{JSON.generate([[target, [true, false]]])}
        IMODULES #{JSON.generate([target])}
        EDGES #{JSON.generate([target, []])}
        SURFACE #{JSON.generate([target, names.map { |name| [name, "axiom"] }])}
        EXPORTED #{entries.size}
      HEADER
      File.write(path, entries.map { |source, entry| JSON.generate([source, entry]) }.join("\n") + "\n")
      ModuleExport.save_header(path, header)
      artifact = File.binread(path)
      saved_header = File.binread("#{path}.header")
      truncated_path = File.join(directory, "truncated.jsonl")
      File.binwrite(truncated_path, artifact.lines[0...-1].join)
      File.binwrite("#{truncated_path}.header", saved_header)
      error = assert_raises(RuntimeError) { ModuleExport.read(truncated_path) }
      assert_equal "module header does not match declarations", error.message
      ModuleExport.save_header(truncated_path, header)
      error = assert_raises(RuntimeError) { ModuleExport.read(truncated_path) }
      assert_equal "incomplete export", error.message

      project = File.expand_path("..", __dir__)
      output_dir = File.join(project, "tmp", "replay-existing", target)
      refute Dir.exist?(output_dir)

      begin
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(project, "tools", "module_replay.rb"),
          "--from-export=#{path}", "--steps=2000000", "--all", target,
          chdir: project
        )
        assert status.success?, "#{stdout}\n#{stderr}"
        assert_includes stdout, "ALL #{names.size} exported declarations"
        assert_includes stdout, "{\"assumed\" => #{names.size}}"
        result = JSON.parse(File.read(File.join(output_dir, "replay.json")))
        assert_equal names.sort, result.keys.sort
        assert result.values.all? { |status, _detail| status == "assumed" }
        assert_equal artifact, File.binread(path)
        assert_equal saved_header, File.binread("#{path}.header")
      ensure
        FileUtils.remove_entry(output_dir) if Dir.exist?(output_dir)
      end
    end
  end

  def test_only_file_preserves_apostrophes_and_unicode_through_cli
    target = "Init.NamedFixture#{Process.pid}#{object_id}"
    names = ["O'Brien", "雪宇宙"]
    entries = names.map do |name|
      [target, row(name, "axiom", sort(1)).merge(
        "nodes" => [], "unsafe" => false, "partial" => false, "details" => {},
        "visibility" => "axiom", "origin" => 0, "importedOrigin" => 0
      )]
    end
    Dir.mktmpdir do |directory|
      path = File.join(directory, "modules.jsonl")
      only_path = File.join(directory, "roots.txt")
      header = <<~HEADER
        MODULES #{JSON.generate([target])}
        ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
        EFFECTIVE #{JSON.generate([[target, [true, false]]])}
        IMODULES #{JSON.generate([target])}
        EDGES #{JSON.generate([target, []])}
        SURFACE #{JSON.generate([target, names.map { |name| [name, "axiom"] }])}
        EXPORTED #{entries.size}
      HEADER
      File.binwrite(path, entries.map { |source, entry| JSON.generate([source, entry]) }.join("\n") + "\n")
      ModuleExport.save_header(path, header)
      File.binwrite(only_path, names.join("\r\n") + "\r\n")
      assert_equal names, ModuleReplay.read_only_roots(only_path)

      project = File.expand_path("..", __dir__)
      output_dir = File.join(project, "tmp", "replay-existing", target)
      refute Dir.exist?(output_dir)
      begin
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(project, "tools", "module_replay.rb"),
          "--from-export=#{path}", "--steps=2000000", "--only-file=#{only_path}", target,
          chdir: project
        )
        assert status.success?, "#{stdout}\n#{stderr}"
        assert_includes stdout, "PARTIAL 2 selected declarations and dependencies"
        result = JSON.parse(File.read(File.join(output_dir, "selected.json")))
        assert_equal names.sort, result.keys.sort
        assert result.values.all? { |status, _detail| status == "assumed" }
      ensure
        FileUtils.remove_entry(output_dir) if Dir.exist?(output_dir)
      end
    end
  end

  def test_only_file_rejects_missing_empty_invalid_and_duplicate_inputs
    Dir.mktmpdir do |directory|
      missing = File.join(directory, "missing.txt")
      error = assert_raises(ArgumentError) { ModuleReplay.read_only_roots(missing) }
      assert_match "does not exist", error.message

      path = File.join(directory, "roots.txt")
      File.binwrite(path, "")
      assert_match "is empty", assert_raises(ArgumentError) { ModuleReplay.read_only_roots(path) }.message
      File.binwrite(path, "A\n\nB\n")
      assert_match "blank line", assert_raises(ArgumentError) { ModuleReplay.read_only_roots(path) }.message
      File.binwrite(path, "A\nA\n")
      assert_match "duplicate", assert_raises(ArgumentError) { ModuleReplay.read_only_roots(path) }.message
      File.binwrite(path, "A\n\xFF".b)
      assert_match "valid UTF-8", assert_raises(ArgumentError) { ModuleReplay.read_only_roots(path) }.message
      File.binwrite(path, "\xEF\xBB\xBFA\n".b)
      assert_match "BOM", assert_raises(ArgumentError) { ModuleReplay.read_only_roots(path) }.message

      project = File.expand_path("..", __dir__)
      script = File.join(project, "tools", "module_replay.rb")
      _stdout, stderr, status = Open3.capture3(RbConfig.ruby, script, "--only-file=#{missing}", chdir: project)
      refute status.success?
      assert_includes stderr, "does not exist"
      File.binwrite(path, "")
      _stdout, stderr, status = Open3.capture3(RbConfig.ruby, script, "--only-file=#{path}", chdir: project)
      refute status.success?
      assert_includes stderr, "is empty"
    end
  end

  def test_checked_environment_rejects_inconsistent_module_indices
    entry = row("A", "axiom", sort(1)).merge("unsafe" => false, "partial" => false,
                                           "details" => {}, "origin" => 1)
    rows = ModuleExport.new([["Base", entry]], 'MODULES ["Base","Other"]')
    error = assert_raises(RuntimeError) do
      ModuleReplay.checked_environment(rows, roots: ["A"], allowed_axioms: ["A"])
    end
    assert_equal "module mismatch: A", error.message
  end

  def test_auxiliary_origins_do_not_create_declarations
    k = MiniLean::Checker.new(module_names: %w[Base Extra])
    k.record_extra_origin("f._boxed", 1)
    assert_equal "Extra", k.module_name_for("f._boxed")
    error = assert_raises(MiniLean::Error) { k.kernel_check(const("f._boxed")) }
    assert_equal :unknownConstant, error.kind
    assert_raises(MiniLean::Error) { k.record_extra_origin("bad", 2) }
    child = k.extend_environment { |c| c.record_extra_origin("f._boxed", 0) }
    assert_equal "Base", child.module_name_for("f._boxed")
    assert_equal "Extra", k.module_name_for("f._boxed")
  end

  def test_module_lookup_prefers_the_table_selected_by_the_final_component
    k = MiniLean::Checker.new(module_names: %w[Declarations Generated])
    generated = %w[f._boxed f._redArg f._closed_1 f._lam_0 f._elambda2 f._cstage4]
    generated += %w[f.«_closed_a.b» f.«~#_lam_x%BB» «x.y»._boxed]
    ordinary = %w[f f._boxed.more f._boxed2 f._lam f._closed]
    ordinary += %w[f.«x._closed_0» f._boxed.1 f.«1»]
    (generated + ordinary).each do |name|
      k.declare(name, sort(1))
      k.record_module_origin(name, 0)
      k.record_extra_origin(name, 1)
      assert_equal sort(1), k.infer(const(name))
      assert_equal(generated.include?(name) ? 1 : 0, k.module_index_for(name))
    end
  end

  def test_origins_only_for_successful_imports
    entries = [row("A", "axiom", sort(1)), row("B", "definition", sort(1), sort(1))]
    replay = ModuleReplay.new(entries, module_names: %w[Base Extra], origins: { "A" => 0, "B" => 1 })
    replay.run
    k = replay.checker
    assert_equal "Base", k.module_name_for("A")
    assert_nil k.module_index_for("B")
    child = k.extend_environment { |c| c.declare("B", sort(1)) }
    assert_nil child.module_name_for("B")
    assert_raises(MiniLean::Error) { child.record_module_origin("B", -1) }
    child.record_module_origin("B", 1)
    assert_equal "Extra", child.module_name_for("B")
    assert_nil k.module_name_for("B")
  end

  def test_metadata_comparison_rejects_incorrect_generated_declaration_info
    replay = ModuleReplay.new([])
    tree = const("Tree")
    replay.checker.inductive({ "Tree" => [sort(1), { "Tree.leaf" => tree, "Tree.node" => pi(tree, tree) }] })
    base = { "levels" => [], "unsafe" => false, "partial" => false, "group" => ["Tree"] }
    family = base.merge("name" => "Tree", "kind" => "inductive", "details" => {
      "params" => 0, "indices" => 0, "nested" => 0, "recursive" => true,
      "reflexive" => false, "constructors" => %w[Tree.leaf Tree.node]
    })
    node = base.merge("name" => "Tree.node", "kind" => "constructor", "details" => {
      "params" => 0, "inductive" => "Tree", "fields" => 1, "index" => 1
    })
    rec = base.merge("name" => "Tree.rec", "kind" => "recursor", "levels" => ["u"], "details" => {
      "params" => 0, "indices" => 0, "motives" => 1, "minors" => 2, "k" => false
    })
    [family, node, rec].each do |entry|
      replay.verify_metadata(entry)
      entry.fetch("details").each_key do |field|
        changed = entry.merge("details" => entry.fetch("details").merge(field => nil))
        error = assert_raises(RuntimeError) { replay.verify_metadata(changed) }
        assert_includes error.message, entry.fetch("name")
      end
    end
    assert_raises(RuntimeError) { replay.verify_metadata(rec.merge("levels" => [])) }
    assert_raises(RuntimeError) { replay.verify_metadata(node.merge("unsafe" => true)) }
    assert_raises(RuntimeError) { replay.verify_metadata(family.merge("group" => ["Other"])) }
  end

  def test_metadata_comparison_rejects_equal_length_level_parameter_renaming
    entry = row("Poly", "axiom", sort(:u)).merge(
      "levels" => ["u"], "unsafe" => false, "partial" => false, "details" => {}
    )
    replay = ModuleReplay.new([entry])
    assert_equal ["assumed"], replay.run(compare_metadata: true).fetch("Poly")
    assert_equal [:u], replay.checker.constant_info("Poly").levels

    renamed = entry.merge("levels" => ["v"])
    error = assert_raises(RuntimeError) { replay.verify_metadata(renamed) }
    assert_equal "wrong level parameter names: Poly", error.message
  end

  def test_universe_parameter_renaming_remains_alpha_equivalent
    first = row("First", "axiom", sort(:u)).merge("levels" => ["u"])
    second = row("Second", "axiom", sort(:v)).merge("levels" => ["v"])
    replay = ModuleReplay.new([first, second])
    results = replay.run
    assert_equal ["assumed"], results.fetch("First")
    assert_equal ["assumed"], results.fetch("Second")
    assert_equal [:u], replay.checker.constant_info("First").levels
    assert_equal [:v], replay.checker.constant_info("Second").levels
  end

  def test_generated_recursor_preserves_source_and_fresh_universe_names
    replay = ModuleReplay.new([])
    replay.checker.inductive(
      { "FreshLevel" => [sort([:succ, :u]),
        { "FreshLevel.mk" => const("FreshLevel", :u, :u_1) }] },
      levels: [:u, :u_1]
    )
    rec = replay.checker.constant_info("FreshLevel.rec")
    # Lean 4.37.1's Parameters.lean fixture verifies this full generated list.
    assert_equal %i[u_2 u u_1], rec.levels
    expected = {
      "name" => "FreshLevel.rec", "kind" => "recursor", "levels" => %w[u_2 u u_1],
      "unsafe" => false, "partial" => false, "group" => ["FreshLevel"],
      "hint" => 0, "details" => { "params" => 0, "indices" => 0, "motives" => 1,
                                    "minors" => 1, "k" => false }
    }
    replay.verify_metadata(expected)
    changed = expected.merge("levels" => %w[u_3 u u_1])
    assert_raises(RuntimeError) { replay.verify_metadata(changed) }

    mutual = ModuleReplay.new([])
    mutual_levels = %i[u u_1]
    left = const("NameMutualLeft", *mutual_levels)
    right = const("NameMutualRight", *mutual_levels)
    mutual.checker.inductive({
      "NameMutualLeft" => [sort([:succ, :u]), { "NameMutualLeft.mk" => pi(right, left) }],
      "NameMutualRight" => [sort([:succ, :u]), { "NameMutualRight.mk" => pi(left, right) }]
    }, levels: mutual_levels)
    %w[NameMutualLeft.rec NameMutualRight.rec].each do |name|
      assert_equal %i[u_2 u u_1], mutual.checker.constant_info(name).levels
      mutual.verify_metadata({
        "name" => name, "kind" => "recursor", "levels" => %w[u_2 u u_1],
        "unsafe" => false, "partial" => false, "group" => %w[NameMutualLeft NameMutualRight],
        "hint" => 0, "details" => { "params" => 0, "indices" => 0,
                                      "motives" => 2, "minors" => 2, "k" => false }
      })
    end
  end

  def test_partial_log_distinguishes_a_bad_proof_from_its_dependents
    gap = row("gap", "theorem", sort(0))
    child = row("child", "theorem", sort(0), const("gap"), ["gap"])
    unused = row("unrelated", "theorem", sort(0))
    Dir.mktmpdir do |directory|
      path = File.join(directory, "progress.jsonl")
      replay = ModuleReplay.new([unused, child, gap])
      _, errors = capture_io { replay.run_logged(path, "Sample", roots: ["child"]) }
      assert_includes errors, "failed gap"
      assert_equal [["gap", "failed", "missing body"], ["child", "blocked", "gap", "failed"]],
                   File.readlines(path).map { |line| JSON.parse(line) }
    end
  end

  def test_logged_progress_includes_results_populated_as_install_side_effects
    entries = [row("root", "theorem", sort(1)), row("root._unsafe_rec", "theorem", sort(1))]
    replay_class = Class.new(ModuleReplay) do
      def replay(_entry)
        record_outcome("root._unsafe_rec", ["checked"])
        ["checked"]
      end

      def verify_metadata(_entry)
        true
      end
    end

    Dir.mktmpdir do |directory|
      path = File.join(directory, "progress.jsonl")
      results = replay_class.new(entries).run_logged(path, "Sample")
      rows = File.readlines(path).map { |line| JSON.parse(line) }
      assert_instance_of Hash, results
      assert_equal ["checked"], results.fetch("root._unsafe_rec")
      assert_equal [["root._unsafe_rec", "checked"], ["root", "checked"]], rows
    end
  end

  def test_dependency_order_and_invalid_body
    base = row("Z", "axiom", sort(1))
    good = row("A", "definition", sort(1), const("Z"), ["Z"])
    bad = row("B", "definition", sort(1), sort(1))
    child = row("C", "definition", sort(1), const("B"), ["B"])
    results = ModuleReplay.new([good, child, bad, base]).run
    assert_equal ["assumed"], results["Z"]
    assert_equal ["checked"], results["A"]
    assert_equal "failed", results["B"].first
    assert_equal ["blocked", "B", "failed"], results["C"]
  end

  def test_missing_proof_and_cycle
    theorem = row("gap", "theorem", sort(0))
    cycle = row("loop", "definition", sort(1), const("loop"), ["loop"])
    results = ModuleReplay.new([theorem, cycle]).run
    assert_equal ["failed", "missing body"], results["gap"]
    assert_equal ["blocked", "loop", "cycle"], results["loop"]
    assert_raises(RuntimeError) { ModuleReplay.new([cycle, cycle]) }
  end

  def test_unsafe_axiom_cannot_leak
    unsafe = row("U", "axiom", sort(1)).merge("unsafe" => true)
    safe = row("S", "definition", sort(1), const("U"), ["U"])
    results = ModuleReplay.new([safe, unsafe]).run
    assert_equal ["assumed", :unsafe], results["U"]
    assert_equal "invalid declaration, it uses unsafe declaration 'U'", results["S"].last
  end

  def test_last_visible_theorem_wins_but_every_proof_is_checked
    header = <<~DATA
      MODULES ["B","A"]
      ROOTS [["A",[true,false]],["B",[true,false]]]
      EFFECTIVE [["A",[true,false]],["B",[true,false]]]
      IMODULES ["A","B"]
      EDGES ["A",[]]
      EDGES ["B",[]]
      SURFACE ["A",[["t","full"]]]
      SURFACE ["B",[["t","full"]]]
    DATA
    type = pi(sort(0), pi(var(0), var(1)))
    proof = lam(sort(0), lam(var(0), var(0)))
    b = row("t", "theorem", type, proof).merge("visibility" => "full", "internal" => "full")
    a = b.merge("body" => ["mdata", [], proof], "differentProof" => true)
    rows = ModuleExport.new([["B", b], ["A", a]], header)
    entry = ModuleReplay.merge_modules(rows).first
    assert_equal proof, entry["body"]
    assert_equal [a], entry["alternatives"]
    assert_equal 0, rows.environment_options.fetch(:import_header).origins.fetch("t")
    assert_equal ["checked"], ModuleReplay.from_export(rows).run.fetch("t")

    a["body"] = sort(0)
    assert_equal "failed", ModuleReplay.from_export(rows).run.fetch("t").first
    b["differentProof"] = true
    error = assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows) }
    assert_equal "wrong imported proof: t", error.message
  end

  def test_public_and_internal_theorems_use_independently_checked_proofs
    header = <<~DATA
      MODULES ["A","B"]
      ROOTS [["A",[true,false]],["B",[false,false]]]
      EFFECTIVE [["A",[true,false]],["B",[false,false]]]
      IMODULES ["A","B"]
      EDGES ["A",[]]
      EDGES ["B",[]]
      SURFACE ["A",[["t","full"]]]
      SURFACE ["B",[["t","full"]]]
    DATA
    type = pi(sort(0), pi(var(0), var(1)))
    proof = lam(sort(0), lam(var(0), var(0)))
    tagged = ["mdata", [], proof]
    t = row("t", "theorem", type, proof).merge("visibility" => "full", "internal" => "full",
      "origin" => 0, "importedOrigin" => 0)
    public_type = pi(sort(0), type[2], name: "P", info: :implicit)
    a = t.merge("type" => public_type, "body" => tagged, "differentProof" => true, "differentType" => true)
    b = t.merge("differentPublicProof" => true, "differentPublicType" => true)
    rows = ModuleExport.new([["A", a], ["B", b]], header)
    replay = ModuleReplay.from_export(rows)
    assert_equal ["checked"], replay.run.fetch("t")
    assert_equal({ "full" => 1 }, replay.verify_exports)
    inside = replay.imported_environment.async_environment(module_mode: true)
    outside = inside.set_exporting(true)
    assert_equal proof, inside.find_constant("t").value
    assert_equal type, inside.find_constant("t").type
    assert_equal public_type, outside.find_constant("t").type
    outside.find_constant("t").type.clear
    assert_equal public_type, outside.find_constant("t").type
    assert_raises(MiniLean::Error) { replay.checker.record_module_origin("t", 0, public_type: sort(1)) }
    assert_equal public_type, replay.checker.find_exported_constant("t").type
    assert_equal tagged, outside.find_constant("t").value
    outside.find_constant("t").value.clear
    assert_equal tagged, outside.find_constant("t").value
    assert_equal proof, outside.to_kernel_env.find_constant("t").value

    a["differentPublicType"] = true
    assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows) }
    a.delete("differentPublicType")
    a["body"] = sort(0)
    assert_equal "failed", ModuleReplay.from_export(rows).run.fetch("t").first
    a["differentPublicProof"] = true
    error = assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows) }
    assert_equal "wrong public proof: t", error.message
  end

  def test_public_and_internal_theorem_views_align_universe_names_by_position
    levels = %w[level1 level0]
    theorem_type = ["ref", 2]
    nodes = [
      ["sort", ["param", "level0", 0]],
      ["const", "P", []],
      ["pi", ["ref", 0], ["ref", 1], "A", "default"]
    ]
    proof = ["lam", ["sort", ["param", "level0", 0]], ["const", "p", []], "A", "default"]
    p = row("P", "axiom", sort(0))
    value = row("p", "axiom", const("P"), nil, ["P"])
    visible = row("shared", "theorem", theorem_type, ["mdata", [], proof], %w[P p]).merge(
      "levels" => levels, "nodes" => nodes, "visibility" => "full", "internal" => "full",
      "origin" => 0, "importedOrigin" => 0, "group" => ["shared"]
    )
    private = row("shared", "theorem", theorem_type, proof, %w[P p]).merge(
      "levels" => levels, "nodes" => nodes, "visibility" => "hidden", "internal" => "full",
      "origin" => 1, "importedOrigin" => 1, "group" => ["shared"]
    )
    entries = ModuleReplay.merge_modules([["Prelude", p], ["Prelude", value], ["Public", visible], ["Private", private]])
    replay = ModuleReplay.new(entries, module_names: %w[Public Private], origins: { "shared" => 1 })

    assert_equal ["checked"], replay.run.fetch("shared")
    checked = replay.checker.find_constant("shared")
    published = replay.checker.find_exported_constant("shared")
    expected_type = Signature.new("shared", theorem_type, levels, proof, nodes: nodes,
                                  preserve_levels: true).type
    assert_equal [:level1, :level0], checked.levels
    assert_equal [:level1, :level0], published.levels
    assert_equal expected_type, checked.type
    assert_equal expected_type, published.type
    refute_equal checked.value, published.value
    expected_proof = Signature.new("shared", theorem_type, levels, proof, nodes: nodes,
                                   preserve_levels: true).proof
    assert_equal expected_proof, checked.value
    assert_equal ["mdata", [], expected_proof], published.value
    assert_raises(MiniLean::Error) do
      replay.checker.record_module_origin("shared", 1, public_type: sort(1))
    end
    assert_raises(MiniLean::Error) do
      replay.checker.record_module_origin("shared", 1, internal_type: sort(1))
    end

    reordered_nodes = nodes.dup
    reordered_nodes[0] = ["sort", ["param", "level1", 0]]
    reordered = private.merge(
      "levels" => levels.reverse,
      "nodes" => reordered_nodes,
      "body" => ["lam", ["sort", ["param", "level1", 0]], ["const", "p", []], "A", "default"]
    )
    assert_raises(RuntimeError) do
      ModuleReplay.merge_modules([["Public", visible], ["Other", reordered]])
    end
  end

  def test_theorem_import_compares_binders_and_keeps_the_checked_proof
    type = pi(sort(0), pi(var(0), var(1)), name: "P")
    proof = lam(sort(0), lam(var(0), var(0)))
    implicit = pi(sort(0), type[2], name: "Q", info: :implicit)
    first = row("t", "theorem", type, proof)
    second = first.merge("type" => implicit)
    axiom = row("t", "axiom", implicit)
    [[first, second], [first, axiom], [axiom, first]].each do |a, b|
      replay = ModuleReplay.from_export([["A", a], ["B", b]])
      assert_equal ["checked"], replay.run.fetch("t")
      assert_equal proof, replay.checker.find_constant("t").value
      assert_equal(b == second ? implicit : type, replay.checker.find_constant("t").type)
    end
    [axiom.merge("unsafe" => true), second.merge("group" => %w[t u]),
     second.merge("levels" => ["u"]), second.merge("type" => ["mdata", [], type])].each do |bad|
      assert_raises(RuntimeError) { ModuleReplay.merge_modules([["A", first], ["B", bad]]) }
    end
  end

  def test_duplicate_axioms_require_a_fully_applied_predicate
    predicate = row("Holds", "axiom", pi(sort(0), sort(0)))
    claim = row("claim", "axiom", pi(sort(0), app(const("Holds"), var(0))), nil, ["Holds"])
    merge = lambda do |a, b|
      ModuleReplay.merge_modules([["Base", predicate], ["A", a], ["B", b]])
    end
    assert_equal [predicate, claim], merge.call(claim, claim)
    assert_raises(RuntimeError) { merge.call(claim, claim.merge("unsafe" => true)) }
    [const("Holds"), app(const("Holds"), sort(0), sort(0)), const("Missing")].each do |type|
      bad = claim.merge("type" => type)
      assert_raises(RuntimeError) { merge.call(bad, bad) }
    end
  end

  def test_identical_data_axioms_and_definitions_still_conflict
    entry = row("A", "axiom", sort(1))
    rows = [["First", entry], ["Second", entry.dup]]
    assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows) }
    definition = row("id", "definition", pi(sort(0), sort(0)), lam(sort(0), var(0)))
    assert_raises(RuntimeError) { ModuleReplay.merge_modules([["A", definition], ["B", definition]]) }
    assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows + [rows.first]) }
    rows.last.last["type"] = sort(0)
    assert_raises(RuntimeError) { ModuleReplay.merge_modules(rows) }
  end
end
