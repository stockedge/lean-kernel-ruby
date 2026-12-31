# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "digest/sha2"
require "pathname"
require "rbconfig"
require "open3"
require_relative "../tools/check_replay_evidence"

class CheckReplayEvidenceTest < Minitest::Test
  def write_target_evidence(directory, target)
    FileUtils.mkdir_p(directory)
    export = File.join(directory, "modules.jsonl")
    entry = {
      "name" => "A", "kind" => "axiom", "type" => ["sort", 1], "levels" => [], "body" => nil,
      "nodes" => [], "unsafe" => false, "partial" => false, "details" => {},
      "visibility" => "axiom", "origin" => 0, "importedOrigin" => 0, "deps" => []
    }
    File.write(export, JSON.generate([target, entry]) + "\n")
    header = <<~HEADER
      MODULES #{JSON.generate([target])}
      ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
      EFFECTIVE #{JSON.generate([[target, [true, false]]])}
      IMODULES #{JSON.generate([target])}
      EDGES #{JSON.generate([target, []])}
      SURFACE #{JSON.generate([target, [["A", "axiom"]]])}
      EXPORTED 1
    HEADER
    ModuleExport.save_header(export, header)

    output_dir = File.join(directory, "replay-output", target)
    FileUtils.mkdir_p(output_dir)
    progress = File.join(output_dir, "progress.jsonl")
    result = File.join(output_dir, "replay.json")
    File.write(progress, JSON.generate(["A", "assumed"]) + "\n")
    File.write(result, JSON.pretty_generate("A" => ["assumed"]) + "\n")
    log = File.join(directory, "process.log")
    File.write(log, "ALL 1 exported declarations\n")
    manifest_path = File.join(directory, "manifest.json")
    command = [RbConfig.ruby, File.expand_path("../tools/module_replay.rb", __dir__), "--all",
               "--from-export=#{export}", "--steps=2000000", "--output-root=#{File.dirname(output_dir)}", target]
    artifacts = {
      "export" => descriptor(directory, export), "exportHeader" => descriptor(directory, "#{export}.header"),
      "progress" => descriptor(directory, progress), "result" => descriptor(directory, result),
      "processLog" => descriptor(directory, log)
    }
    manifest = {
      "manifestVersion" => 1, "target" => target, "steps" => 2_000_000, "runId" => "a1b2c3d4e5f6",
      "checkerFingerprint" => ModuleReplay.checker_fingerprint,
      "toolchain" => File.read(File.join(ReplayEvidenceCheck::PROJECT_ROOT, "lean-toolchain"), encoding: "UTF-8").strip,
      "sourceRevision" => "abc123def456", "sourceDirty" => false,
      "wrapperSha256" => Digest::SHA256.file(File.join(ReplayEvidenceCheck::PROJECT_ROOT, "tools", "verified_replay.rb")).hexdigest,
      "replayProgressSourceSha256" => Digest::SHA256.file(File.join(ReplayEvidenceCheck::PROJECT_ROOT, "tools", "replay_progress.rb")).hexdigest,
      "processExitCode" => 0, "processSignal" => nil,
      "processStartedAt" => "2026-12-30T10:00:00.000000Z", "processFinishedAt" => "2026-12-30T10:00:01.000000Z",
      "processArgv" => command, "artifacts" => artifacts,
      "replayProgressSha256" => artifacts.fetch("progress").fetch("sha256"),
      "audit" => { "processSucceeded" => true, "exportCoverage" => true, "outcomesValid" => true,
                    "progressComplete" => true, "replayRecordsConsistent" => true,
                    "exportStable" => true, "sourceStable" => true, "passed" => true,
                    "statusCounts" => { "assumed" => 1 }, "errors" => [] }
    }
    File.write(manifest_path, JSON.pretty_generate(manifest) + "\n")
    [manifest_path, manifest]
  end

  def descriptor(base, path)
    { "path" => Pathname.new(File.expand_path(path)).relative_path_from(Pathname.new(base)).to_s,
      "sha256" => Digest::SHA256.file(path).hexdigest }
  end

  def test_rechecks_hashes_export_statuses_progress_and_current_fingerprints
    Dir.mktmpdir do |directory|
      manifest_path, = write_target_evidence(directory, "Init.EvidenceFixture")
      report = ReplayEvidenceCheck.check(manifest_path)
      assert_equal "Init.EvidenceFixture", report.fetch("target")
      assert_equal({ "assumed" => 1 }, report.fetch("statusCounts"))
      assert_equal true, report.fetch("progressComplete")
      assert_equal true, report.fetch("replayRecordsConsistent")
      assert_equal false, report.fetch("processProvenanceCryptographicallyVerified")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby,
                                              File.join(ReplayEvidenceCheck::PROJECT_ROOT, "tools", "check_replay_evidence.rb"),
                                              manifest_path,
                                              chdir: ReplayEvidenceCheck::PROJECT_ROOT)
      assert status.success?, "#{stdout}\n#{stderr}"
      assert_equal true, JSON.parse(stdout).fetch("manifestClaimsMatch")
    end
  end

  def test_rejects_artifact_tampering_and_false_audit_claims
    Dir.mktmpdir do |directory|
      manifest_path, manifest = write_target_evidence(directory, "Init.EvidenceFixture")
      process_log = File.join(directory, manifest.fetch("artifacts").fetch("processLog").fetch("path"))
      File.write(process_log, "edited\n")
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(manifest_path) }
      assert_includes error.message, "processLog SHA-256 mismatch"
    end

    Dir.mktmpdir do |directory|
      manifest_path, manifest = write_target_evidence(directory, "Init.EvidenceFixture")
      manifest["audit"]["progressComplete"] = false
      File.write(manifest_path, JSON.pretty_generate(manifest))
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(manifest_path) }
      assert_includes error.message, "audit claim mismatch: progressComplete"
    end
  end

  def test_rejects_wrong_current_checker_and_duplicate_result_keys
    Dir.mktmpdir do |directory|
      manifest_path, manifest = write_target_evidence(directory, "Init.EvidenceFixture")
      manifest["checkerFingerprint"] = "0" * 64
      File.write(manifest_path, JSON.pretty_generate(manifest))
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(manifest_path) }
      assert_includes error.message, "checker fingerprint mismatch"
    end

    Dir.mktmpdir do |directory|
      manifest_path, manifest = write_target_evidence(directory, "Init.EvidenceFixture")
      result_path = File.join(directory, manifest.fetch("artifacts").fetch("result").fetch("path"))
      File.write(result_path, '{"A":["assumed"],"A":["checked"]}')
      manifest["artifacts"]["result"]["sha256"] = Digest::SHA256.file(result_path).hexdigest
      File.write(manifest_path, JSON.pretty_generate(manifest))
      error = assert_raises(JSON::ParserError) { ReplayEvidenceCheck.check(manifest_path) }
      assert_match(/duplicate key|invalid result JSON/, error.message)
    end
  end

  def test_rejects_missing_files_and_kind_invalid_outcomes_even_with_updated_hash
    Dir.mktmpdir do |directory|
      manifest_path, manifest = write_target_evidence(directory, "Init.EvidenceFixture")
      manifest["artifacts"]["result"]["path"] = "replay-output/Init.EvidenceFixture/missing.json"
      File.write(manifest_path, JSON.pretty_generate(manifest))
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(manifest_path) }
      assert_includes error.message, "result is not a regular file"
    end

    Dir.mktmpdir do |directory|
      manifest_path, manifest = write_target_evidence(directory, "Init.EvidenceFixture")
      result_path = File.join(directory, manifest.fetch("artifacts").fetch("result").fetch("path"))
      File.write(result_path, JSON.pretty_generate("A" => ["checked"]) + "\n")
      manifest["artifacts"]["result"]["sha256"] = Digest::SHA256.file(result_path).hexdigest
      File.write(manifest_path, JSON.pretty_generate(manifest))
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(manifest_path) }
      assert_includes error.message, "shard outcome mismatch"
    end
  end

  def test_aggregate_checks_separately_generated_init_std_and_lean_evidence
    Dir.mktmpdir do |directory|
      manifests = %w[Init Std Lean].map do |target|
        manifest_path, = write_target_evidence(File.join(directory, target.tr(".", "_")), target)
        manifest_path
      end
      aggregate_path = File.join(directory, "aggregate.json")
      references = manifests.map do |path|
        { "manifestPath" => Pathname.new(path).relative_path_from(Pathname.new(directory)).to_s,
          "sha256" => Digest::SHA256.file(path).hexdigest }
      end
      File.write(aggregate_path, JSON.pretty_generate("manifestVersion" => 1, "kind" => "aggregate",
                                                     "targets" => references) + "\n")
      report = ReplayEvidenceCheck.check(aggregate_path)
      assert_equal 3, report.fetch("targetCount")
      assert_equal %w[Init Lean Std], report.fetch("targetNames")
      assert_equal %w[Init Lean Std], report.fetch("prefixes")
    end
  end

  def test_aggregate_rejects_duplicate_targets_and_missing_prefix
    Dir.mktmpdir do |directory|
      one, = write_target_evidence(File.join(directory, "one"), "Init.One")
      two, = write_target_evidence(File.join(directory, "two"), "Init.Two")
      aggregate_path = File.join(directory, "aggregate.json")
      references = [one, two].map do |path|
        { "manifestPath" => Pathname.new(path).relative_path_from(Pathname.new(directory)).to_s,
          "sha256" => Digest::SHA256.file(path).hexdigest }
      end
      File.write(aggregate_path, JSON.pretty_generate("manifestVersion" => 1, "kind" => "aggregate",
                                                     "targets" => references))
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(aggregate_path) }
      assert_includes error.message, "aggregate must contain exactly Init, Std and Lean"
    end
  end

  def test_aggregate_rejects_submodule_manifests
    Dir.mktmpdir do |directory|
      manifests = %w[Init.Prelude Std.Data Lean.Expr].map do |target|
        path, = write_target_evidence(File.join(directory, target.tr(".", "_")), target)
        path
      end
      aggregate_path = File.join(directory, "aggregate.json")
      references = manifests.map do |path|
        { "manifestPath" => Pathname.new(path).relative_path_from(Pathname.new(directory)).to_s,
          "sha256" => Digest::SHA256.file(path).hexdigest }
      end
      File.write(aggregate_path, JSON.pretty_generate("manifestVersion" => 1, "kind" => "aggregate",
                                                     "targets" => references))
      error = assert_raises(RuntimeError) { ReplayEvidenceCheck.check(aggregate_path) }
      assert_includes error.message, "aggregate must contain exactly Init, Std and Lean"
    end
  end
end
