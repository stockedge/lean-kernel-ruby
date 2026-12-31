# frozen_string_literal: true

require "digest/sha2"
require "json"
require "open3"
require "optparse"
require "pathname"
require "rbconfig"
require "securerandom"
require "time"
require_relative "module_replay"
require_relative "replay_progress"

module VerifiedReplay
  class Error < StandardError; end
  ROOT = File.realpath(File.expand_path("..", __dir__))
  MANIFEST_VERSION = 1

  def self.ensure_safe_tmp_root!(root: ROOT)
    root_path = File.realpath(File.expand_path(root))
    expected = File.join(root_path, "tmp")
    raise Error, "refusing symlink or redirected tmp root: #{expected}" if File.symlink?(expected)
    unless File.exist?(expected)
      begin
        Dir.mkdir(expected)
      rescue Errno::EEXIST
        # Another caller may have created it; the checks below still decide
        # whether the resulting path is a real, direct child directory.
      end
    end
    raise Error, "tmp root is not a directory: #{expected}" unless File.directory?(expected)

    actual = File.realpath(expected)
    same = if File::ALT_SEPARATOR
      actual.casecmp?(expected)
    else
      actual == expected
    end
    raise Error, "refusing redirected tmp root: #{expected} -> #{actual}" unless same

    actual
  rescue Errno::ENOENT, Errno::ENOTDIR => error
    raise Error, "cannot safely initialize tmp root: #{error.message}"
  end

  class Runner
    def initialize(export_path:, target:, steps:, evidence_root: File.join(ROOT, "tmp", "verified-replay"))
      raise ArgumentError, "expected one Init, Std or Lean target" unless target.is_a?(String) && ModuleReplay::TARGET.match?(target)
      raise ArgumentError, "steps must be a positive Integer" unless steps.is_a?(Integer) && steps.positive?

      @export_path = File.expand_path(export_path)
      @target = target
      @steps = steps
      VerifiedReplay.ensure_safe_tmp_root!
      @evidence_root = File.expand_path(evidence_root)
      raise ArgumentError, "evidence root must be inside this checkout tmp" unless within_tmp?(@evidence_root)
    end

    def run
      @run_id = SecureRandom.hex(6)
      lock_target
      started_at = Time.now.utc
      preflight_export
      @run_dir = create_evidence_directory(started_at)
      output_root = File.join(@run_dir, "replay-output")
      Dir.mkdir(output_root)
      export_sha_before = sha256(@export_path)
      header_path = "#{@export_path}.header"
      header_sha_before = sha256(header_path)
      checker_before = ModuleReplay.checker_fingerprint
      wrapper_before = sha256(__FILE__)
      progress_tool_before = sha256(File.join(ROOT, "tools", "replay_progress.rb"))
      source_revision = git_revision
      source_dirty = git_dirty?

      command = [RbConfig.ruby, File.join(ROOT, "tools", "module_replay.rb"), "--all",
                 "--from-export=#{@export_path}", "--steps=#{@steps}", "--output-root=#{output_root}", @target]
      process_started = Time.now.utc
      status = execute(command, File.join(@run_dir, "process.log"))
      process_finished = Time.now.utc
      output_dir = File.join(output_root, @target)
      progress_path = File.join(output_dir, "progress.jsonl")
      result_path = File.join(output_dir, "replay.json")

      export_sha_after = safe_sha256(@export_path)
      header_sha_after = safe_sha256(header_path)
      checker_after = ModuleReplay.checker_fingerprint
      wrapper_after = safe_sha256(__FILE__)
      progress_tool_after = safe_sha256(File.join(ROOT, "tools", "replay_progress.rb"))
      audit = audit_results(progress_path, result_path, status,
                            export_sha_before, export_sha_after, header_sha_before, header_sha_after,
                            checker_before, checker_after, wrapper_before, wrapper_after,
                            progress_tool_before, progress_tool_after)
      artifacts = {
        "export" => artifact(@export_path),
        "exportHeader" => artifact(header_path),
        "progress" => artifact(progress_path),
        "result" => artifact(result_path),
        "processLog" => artifact(File.join(@run_dir, "process.log"))
      }
      manifest = {
        "manifestVersion" => MANIFEST_VERSION,
        "target" => @target,
        "steps" => @steps,
        "runId" => @run_id,
        "checkerFingerprint" => checker_before,
        "toolchain" => File.read(File.join(ROOT, "lean-toolchain"), encoding: "UTF-8").strip,
        "sourceRevision" => source_revision,
        "sourceDirty" => source_dirty,
        "wrapperSha256" => wrapper_before,
        "replayProgressSha256" => artifacts.fetch("progress").fetch("sha256"),
        "replayProgressSourceSha256" => progress_tool_before,
        "processExitCode" => status&.exitstatus,
        "processSignal" => status&.termsig,
        "processStartedAt" => process_started.iso8601(6),
        "processFinishedAt" => process_finished.iso8601(6),
        "processArgv" => command,
        "artifacts" => artifacts,
        "audit" => audit
      }
      manifest_path = File.join(@run_dir, "manifest.json")
      write_manifest(manifest_path, manifest)
      { "manifestPath" => manifest_path, "manifest" => manifest }
    ensure
      release_lock if @run_id
    end

    private

    def preflight_export
      raise Error, "refusing symlink export" if File.symlink?(@export_path)
      raise Error, "export is not a regular file" unless File.file?(@export_path)
      raise Error, "refusing symlink export header" if File.symlink?("#{@export_path}.header")

      rows = ModuleReplay.read_existing_export(@export_path, target: @target)
      rows = nil
      GC.start
    end

    def lock_target
      FileUtils.mkdir_p(@evidence_root)
      lock_dir = File.join(@evidence_root, ".locks")
      FileUtils.mkdir_p(lock_dir)
      raise Error, "lock directory resolves outside tmp" unless within_tmp?(lock_dir)
      @lock_path = File.join(lock_dir, "#{Digest::SHA256.hexdigest(@target)}.lock")
      File.open(@lock_path, File::WRONLY | File::CREAT | File::EXCL, 0o600) { |file| file.write(@run_id) }
    rescue Errno::EEXIST
      raise Error, "verified replay overlap for #{@target}; refusing to run"
    end

    def release_lock
      File.delete(@lock_path) if @lock_path && File.file?(@lock_path) && File.read(@lock_path) == @run_id
    rescue SystemCallError
      nil
    end

    def create_evidence_directory(started_at)
      slug = Digest::SHA256.hexdigest(@target)[0, 10]
      parent = File.join(@evidence_root, slug)
      raise Error, "evidence target directory is a symlink" if File.symlink?(parent)
      FileUtils.mkdir_p(parent)
      raise Error, "evidence target directory resolves outside tmp" unless within_tmp?(parent)
      stamp = started_at.strftime("%Y%m%dT%H%M%SZ")
      path = File.join(parent, "#{stamp}-#{@run_id}")
      Dir.mkdir(path)
      path
    rescue Errno::EEXIST
      raise Error, "evidence directory collision; refusing stale output"
    end

    def execute(command, log_path)
      status = nil
      Open3.popen2e(*command, chdir: ROOT) do |stdin, output, waiter|
        stdin.close
        File.open(log_path, "wb") { |log| IO.copy_stream(output, log) }
        status = waiter.value
      end
      status
    rescue SystemCallError => error
      File.write(log_path, "could not start replay process: #{error.message}\n", mode: "wb")
      nil
    end

    def audit_results(progress_path, result_path, status, export_before, export_after,
                      header_before, header_after, checker_before, checker_after,
                      wrapper_before, wrapper_after, progress_tool_before, progress_tool_after)
      errors = []
      full_coverage = outcomes_valid = false
      progress_report = nil
      status_counts = {}
      if regular_file?(progress_path) && regular_file?(result_path)
        begin
          rows = ModuleReplay.read_existing_export(@export_path, target: @target)
          entries = ModuleReplay.merge_modules(rows)
          results = JSON.parse(File.read(result_path, encoding: "UTF-8"), allow_duplicate_key: false)
          expected = entries.map { |entry| entry.fetch("name") }.sort
          full_coverage = results.is_a?(Hash) && results.keys.sort == expected
          if full_coverage
            ModuleReplay.validate_replay_results!(results, entries)
            outcomes_valid = true
            status_counts = results.values.map(&:first).tally.sort.to_h
          else
            errors << "result names do not exactly cover exported declarations"
          end
          progress_report = ReplayProgress::Auditor.new(entries).audit(
            File.binread(progress_path), replay_results: results,
            progress_mtime: File.stat(progress_path).mtime, result_mtime: File.stat(result_path).mtime
          )
        rescue StandardError => error
          errors << "output audit failed: #{error.message}"
        end
      else
        errors << "replay process did not produce progress.jsonl and replay.json"
      end
      process_ok = status&.success? || false
      export_stable = export_before && export_after && export_before == export_after &&
                      header_before && header_after && header_before == header_after
      source_stable = checker_before == checker_after && wrapper_before == wrapper_after &&
                      progress_tool_before == progress_tool_after
      progress_complete = progress_report&.fetch("progressComplete", false) || false
      records_consistent = progress_report&.fetch("replayRecordsConsistent", false) || false
      passed = process_ok && full_coverage && outcomes_valid && progress_complete && records_consistent &&
               export_stable && source_stable
      errors << "child process exit status was not zero" unless process_ok
      errors << "export or header changed during replay" unless export_stable
      errors << "checker or wrapper source changed during replay" unless source_stable
      {
        "processSucceeded" => process_ok,
        "exportCoverage" => full_coverage,
        "outcomesValid" => outcomes_valid,
        "progressComplete" => progress_complete,
        "replayRecordsConsistent" => records_consistent,
        "exportStable" => !!export_stable,
        "sourceStable" => !!source_stable,
        "passed" => !!passed,
        "statusCounts" => status_counts,
        "errors" => errors
      }
    end

    def artifact(path)
      { "path" => Pathname.new(File.expand_path(path)).relative_path_from(Pathname.new(@run_dir)).to_s,
        "sha256" => safe_sha256(path) }
    end

    def write_manifest(path, manifest)
      File.open(path, File::WRONLY | File::CREAT | File::EXCL, 0o600) do |file|
        file.write(JSON.pretty_generate(manifest))
        file.write("\n")
      end
    end

    def git_revision
      output, status = Open3.capture2("git", "rev-parse", "--short=12", "HEAD", chdir: ROOT)
      status.success? ? output.strip : nil
    rescue SystemCallError
      nil
    end

    def git_dirty?
      output, status = Open3.capture2("git", "status", "--porcelain", "--", "lib", "tools/module_replay.rb",
                                     "tools/module_export.rb", "tools/module_nodes.rb", "tools/signature.rb",
                                     "tools/import_conflicts.rb", "tools/replay_progress.rb",
                                     "tools/verified_replay.rb", chdir: ROOT)
      !status.success? || !output.empty?
    rescue SystemCallError
      true
    end

    def sha256(path) = Digest::SHA256.file(path).hexdigest
    def safe_sha256(path) = regular_file?(path) ? sha256(path) : nil
    def regular_file?(path) = File.file?(path) && !File.symlink?(path)

    def within_tmp?(path)
      tmp = File.join(ROOT, "tmp")
      return false unless path.start_with?(tmp + File::SEPARATOR)

      ancestor = path
      ancestor = File.dirname(ancestor) until File.exist?(ancestor) || File.symlink?(ancestor)
      real_tmp = File.realpath(tmp)
      real_ancestor = File.realpath(ancestor)
      real_ancestor == real_tmp || real_ancestor.start_with?(real_tmp + File::SEPARATOR)
    rescue SystemCallError
      false
    end
  end

  def self.run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.banner = "Usage: ruby tools/verified_replay.rb --from-export=PATH --target=MODULE --steps=N"
      parser.on("--from-export=PATH", String) { |path| options[:export_path] = path }
      parser.on("--target=MODULE", String) { |target| options[:target] = target }
      parser.on("--steps=N", Integer) { |steps| options[:steps] = steps }
    end.parse!(argv)
    raise ArgumentError, "unexpected positional arguments" unless argv.empty?
    raise ArgumentError, "--from-export is required" unless options[:export_path]
    raise ArgumentError, "--target is required" unless options[:target]
    raise ArgumentError, "--steps is required" unless options[:steps]

    result = Runner.new(**options).run
    puts JSON.pretty_generate(result)
    result.dig("manifest", "audit", "passed") ? 0 : 1
  rescue ArgumentError, JSON::ParserError, RuntimeError, SystemCallError, KeyError => error
    warn "VERIFIED REPLAY FAILED: #{error.message}"
    2
  end
end

exit VerifiedReplay.run(ARGV) if $PROGRAM_NAME == __FILE__
