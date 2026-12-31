# frozen_string_literal: true

require "digest/sha2"
require "json"
require "pathname"
require "time"
require_relative "audit_full_replay"
require_relative "replay_progress"

module ReplayEvidenceCheck
  MANIFEST_VERSION = 1
  PROJECT_ROOT = File.expand_path("..", __dir__)
  ARTIFACT_KEYS = %w[export exportHeader progress result processLog].freeze
  PREFIXES = %w[Init Std Lean].freeze

  module_function

  def check(path)
    manifest_path = checked_file(path, "manifest")
    manifest = parse_json_file(manifest_path, "manifest")
    raise "unsupported manifest version" unless manifest["manifestVersion"] == MANIFEST_VERSION
    manifest["kind"] == "aggregate" ? check_aggregate(manifest, manifest_path) : check_target(manifest, manifest_path)
  rescue KeyError => error
    raise "manifest is missing #{error.key}"
  end

  def check_target(manifest, manifest_path)
    raise "target manifest must be an object" unless manifest.is_a?(Hash)
    raise "unsupported target manifest version" unless manifest["manifestVersion"] == MANIFEST_VERSION
    raise "target manifest has invalid kind" if manifest.key?("kind") && manifest["kind"] != "target"
    target = manifest.fetch("target")
    raise "invalid target" unless target.is_a?(String) && ModuleReplay::TARGET.match?(target)
    steps = manifest.fetch("steps")
    raise "invalid step limit" unless steps.is_a?(Integer) && steps.positive?
    run_id = manifest.fetch("runId")
    raise "invalid run id" unless run_id.is_a?(String) && /\A[0-9a-f]{12}\z/i.match?(run_id)
    raise "checker fingerprint mismatch" unless manifest.fetch("checkerFingerprint") == ModuleReplay.checker_fingerprint
    toolchain = File.read(File.join(PROJECT_ROOT, "lean-toolchain"), encoding: "UTF-8").strip
    raise "Lean toolchain mismatch" unless manifest.fetch("toolchain") == toolchain
    wrapper = File.join(PROJECT_ROOT, "tools", "verified_replay.rb")
    raise "verified replay wrapper is missing" unless File.file?(wrapper)
    raise "verified replay wrapper hash mismatch" unless manifest.fetch("wrapperSha256") == Digest::SHA256.file(wrapper).hexdigest
    progress_source = File.join(PROJECT_ROOT, "tools", "replay_progress.rb")
    raise "replay progress source hash mismatch" unless manifest.fetch("replayProgressSourceSha256") == Digest::SHA256.file(progress_source).hexdigest
    revision = manifest.fetch("sourceRevision")
    raise "invalid source revision" unless revision.is_a?(String) && !revision.empty?
    raise "invalid source dirty flag" unless [true, false].include?(manifest.fetch("sourceDirty"))
    artifacts = manifest.fetch("artifacts")
    raise "artifacts must be an object" unless artifacts.is_a?(Hash)
    paths = ARTIFACT_KEYS.to_h { |key| [key, verify_artifact(manifest_path, artifacts.fetch(key), key)] }
    raise "progress SHA-256 field mismatch" unless manifest.fetch("replayProgressSha256") == artifacts.fetch("progress").fetch("sha256")
    export_path = paths.fetch("export")
    raise "export header path mismatch" unless paths.fetch("exportHeader") == "#{export_path}.header"
    validate_process!(manifest, target, steps, export_path)

    result = FullReplayAudit.audit(paths.fetch("result"), export_path: export_path, target: target)
    raise "result export digest mismatch" unless result.fetch("exportSha256") == artifacts.fetch("export").fetch("sha256")
    results = parse_json_file(paths.fetch("result"), "result")
    rows = ModuleReplay.read_existing_export(export_path, target: target)
    entries = ModuleReplay.merge_modules(rows)
    progress = ReplayProgress::Auditor.new(entries).audit(
      File.binread(paths.fetch("progress")), replay_results: results,
      progress_mtime: File.stat(paths.fetch("progress")).mtime,
      result_mtime: File.stat(paths.fetch("result")).mtime
    )
    raise "progress is incomplete" unless progress.fetch("progressComplete")
    raise "progress and result records are inconsistent" unless progress.fetch("replayRecordsConsistent")
    verify_claims!(manifest.fetch("audit"), result, progress)

    {
      "evidenceCheckVersion" => 1, "target" => target,
      "declarationCount" => result.fetch("declarationCount"), "statusCounts" => result.fetch("statusCounts"),
      "artifactHashesMatch" => true, "currentSourceMatches" => true,
      "processRecord" => { "exitCode" => 0, "signal" => nil },
      "producerStabilityClaims" => { "exportStable" => true, "sourceStable" => true },
      "progressComplete" => true, "replayRecordsConsistent" => true, "manifestClaimsMatch" => true,
      "processProvenanceCryptographicallyVerified" => false, "replayedByAudit" => false
    }
  rescue KeyError => error
    raise "manifest is missing #{error.key}"
  end

  def check_aggregate(manifest, manifest_path)
    raise "aggregate manifest must be an object" unless manifest.is_a?(Hash)
    references = manifest.fetch("targets")
    raise "aggregate targets must be a nonempty array" unless references.is_a?(Array) && !references.empty?
    checked = references.map do |reference|
      raise "aggregate target reference must be an object" unless reference.is_a?(Hash)
      raise "aggregate target reference has invalid keys" unless reference.keys.sort == %w[manifestPath sha256]
      child_path = verify_artifact(manifest_path,
                                   { "path" => reference.fetch("manifestPath"), "sha256" => reference.fetch("sha256") },
                                   "child manifest")
      child_manifest = parse_json_file(child_path, "child manifest")
      raise "aggregate child must be a target manifest" if child_manifest["kind"] == "aggregate"
      check_target(child_manifest, child_path)
    end
    names = checked.map { |item| item.fetch("target") }
    raise "aggregate has duplicate targets" unless names.uniq.size == names.size
    raise "aggregate must contain exactly Init, Std and Lean" unless names.sort == PREFIXES.sort
    { "evidenceCheckVersion" => 1, "kind" => "aggregate", "targets" => checked,
      "targetNames" => names.sort, "targetCount" => checked.size, "prefixes" => PREFIXES.sort,
      "artifactHashesMatch" => true,
      "currentSourceMatches" => true, "processProvenanceCryptographicallyVerified" => false,
      "replayedByAudit" => false }
  rescue KeyError => error
    raise "aggregate manifest is missing #{error.key}"
  end

  def verify_claims!(claims, result, progress)
    raise "audit claims must be an object" unless claims.is_a?(Hash)
    expected = {
      "processSucceeded" => true,
      "exportCoverage" => result.fetch("fullExportCoverage"),
      "outcomesValid" => result.fetch("currentOutcomeValidation"),
      "progressComplete" => progress.fetch("progressComplete"),
      "replayRecordsConsistent" => progress.fetch("replayRecordsConsistent"),
      "exportStable" => true,
      "sourceStable" => true,
      "passed" => true,
      "statusCounts" => result.fetch("statusCounts")
    }
    expected.each do |key, value|
      raise "audit claim mismatch: #{key}" unless claims.fetch(key) == value
    end
    raise "audit errors must be an empty array" unless claims.fetch("errors") == []
    true
  rescue KeyError => error
    raise "audit claims are missing #{error.key}"
  end
  private_class_method :verify_claims!

  def validate_process!(manifest, target, steps, export_path)
    raise "replay process did not record exit code 0" unless manifest.fetch("processExitCode") == 0
    raise "replay process recorded a signal" unless manifest.fetch("processSignal").nil?
    started = Time.iso8601(manifest.fetch("processStartedAt"))
    finished = Time.iso8601(manifest.fetch("processFinishedAt"))
    raise "invalid replay process time range" if finished < started
    argv = manifest.fetch("processArgv")
    raise "invalid replay process argv" unless argv.is_a?(Array) && argv.all? { |arg| arg.is_a?(String) }
    raise "process argv target mismatch" unless argv.include?(target)
    raise "process argv lacks --all" unless argv.include?("--all")
    raise "process argv step limit mismatch" unless argv.include?("--steps=#{steps}")
    export_arg = argv.find { |arg| arg.start_with?("--from-export=") }
    raise "process argv export mismatch" unless export_arg && File.expand_path(export_arg.delete_prefix("--from-export=")) == export_path
  rescue KeyError => error
    raise "process record is missing #{error.key}"
  rescue ArgumentError
    raise "invalid replay process timestamp"
  end
  private_class_method :validate_process!

  def verify_artifact(manifest_path, descriptor, label)
    raise "#{label} descriptor must be an object" unless descriptor.is_a?(Hash)
    relative = descriptor.fetch("path")
    digest = descriptor.fetch("sha256")
    raise "invalid #{label} path" unless relative.is_a?(String) && !relative.empty?
    raise "#{label} path must be relative" if Pathname.new(relative).absolute?
    raise "invalid #{label} SHA-256" unless digest.is_a?(String) && /\A[0-9a-f]{64}\z/.match?(digest)
    full_path = checked_file(File.expand_path(relative, File.dirname(manifest_path)), label)
    raise "#{label} SHA-256 mismatch" unless Digest::SHA256.file(full_path).hexdigest == digest
    full_path
  rescue KeyError => error
    raise "#{label} descriptor is missing #{error.key}"
  end
  private_class_method :verify_artifact

  def checked_file(path, label)
    full_path = File.expand_path(path)
    Pathname.new(full_path).ascend do |component|
      raise "refusing symlink in #{label} path: #{component}" if File.symlink?(component.to_s)
    end
    raise "#{label} is not a regular file: #{full_path}" unless File.file?(full_path)
    full_path
  end
  private_class_method :checked_file

  def parse_json_file(path, label)
    JSON.parse(File.read(path, encoding: "UTF-8"), allow_duplicate_key: false)
  rescue JSON::ParserError => error
    raise "invalid #{label} JSON: #{error.message}"
  end
  private_class_method :parse_json_file
end

if $PROGRAM_NAME == __FILE__
  begin
    manifest = ARGV.fetch(0) { abort "usage: ruby tools/check_replay_evidence.rb MANIFEST.json" }
    abort "pass one manifest path" unless ARGV.length == 1
    puts JSON.pretty_generate(ReplayEvidenceCheck.check(manifest))
  rescue ArgumentError, JSON::ParserError, RuntimeError, SystemCallError, KeyError => error
    abort "REPLAY EVIDENCE CHECK FAILED: #{error.message}"
  end
end
