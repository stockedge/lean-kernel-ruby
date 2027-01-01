# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "fileutils"
require "securerandom"
require "tmpdir"
require "open3"
require "rbconfig"
require_relative "../tools/verified_replay"
require_relative "../tools/check_replay_evidence"

class VerifiedReplayTest < Minitest::Test
  class JunctionUnavailable < StandardError; end

  TARGET = "Init.VerifiedReplayFixture"
  AXIOMS = %w[Classical.choice Quot.lcInv Quot.sound isScalarObj lcAny lcCast lcErased lcProof
              lcUnreachable lcVoid sorryAx].freeze

  def setup
    VerifiedReplay.ensure_safe_tmp_root!
    @base = File.join(VerifiedReplay::ROOT, "tmp", "verified-replay-test-#{Process.pid}-#{SecureRandom.hex(4)}")
    Dir.mkdir(@base)
    @export_path = File.join(@base, "modules.jsonl")
    write_fixture_export(@export_path, TARGET, AXIOMS)
  end

  def teardown
    FileUtils.remove_entry(@base) if @base && File.directory?(@base)
  end

  def test_runs_small_full_replay_and_emits_recheckable_evidence_manifest
    evidence_root = File.join(@base, "evidence")
    result = VerifiedReplay::Runner.new(export_path: @export_path, target: TARGET, steps: 100,
                                        evidence_root: evidence_root).run
    manifest = result.fetch("manifest")
    log = File.read(File.join(File.dirname(result.fetch("manifestPath")), "process.log"))
    evidence_parent = File.dirname(result.fetch("manifestPath"))
    children = Dir.glob(File.join(evidence_parent, "**", "*"))
    assert manifest.dig("audit", "passed"), "#{JSON.pretty_generate(manifest)}\n#{log}\n#{children.inspect}"
    assert_equal 0, manifest.fetch("processExitCode")
    assert_equal TARGET, manifest.fetch("target")
    assert_equal 100, manifest.fetch("steps")
    assert_equal AXIOMS.size, manifest.dig("audit", "statusCounts").fetch("assumed")
    assert_equal %w[export exportHeader processLog progress result], manifest.fetch("artifacts").keys.sort
    manifest.fetch("artifacts").each_value do |artifact|
      assert artifact.fetch("path").is_a?(String)
      assert_match(/\A[0-9a-f]{64}\z/, artifact.fetch("sha256"))
    end
    assert File.file?(result.fetch("manifestPath"))
    rechecked = ReplayEvidenceCheck.check(result.fetch("manifestPath"))
    assert_equal true, rechecked.fetch("artifactHashesMatch")
    assert_equal true, rechecked.fetch("replayRecordsConsistent")
  end

  def test_refuses_an_existing_target_lock_without_removing_it
    evidence_root = File.join(@base, "locked")
    lock_dir = File.join(evidence_root, ".locks")
    FileUtils.mkdir_p(lock_dir)
    lock_path = File.join(lock_dir, "#{Digest::SHA256.hexdigest(TARGET)}.lock")
    File.write(lock_path, "other-run")
    error = assert_raises(VerifiedReplay::Error) do
      VerifiedReplay::Runner.new(export_path: @export_path, target: TARGET, steps: 100,
                                 evidence_root: evidence_root).run
    end
    assert_match(/overlap/, error.message)
    assert_equal "other-run", File.read(lock_path)
  end

  def test_nonzero_module_replay_exit_cannot_produce_passed_manifest
    bad_target = "Init.VerifiedReplayBadFixture"
    bad_export = File.join(@base, "bad-modules.jsonl")
    write_fixture_export(bad_export, bad_target, ["notAnExpectedAxiom"])
    result = VerifiedReplay::Runner.new(export_path: bad_export, target: bad_target, steps: 100,
                                        evidence_root: File.join(@base, "bad-evidence")).run
    audit = result.fetch("manifest").fetch("audit")
    assert_equal false, audit.fetch("processSucceeded")
    assert_equal false, audit.fetch("passed")
    assert_equal 1, result.fetch("manifest").fetch("processExitCode")
    assert_equal true, audit.fetch("progressComplete")
    assert_equal true, audit.fetch("replayRecordsConsistent")
  end

  def test_module_replay_output_root_requires_fresh_in_checkout_tmp_directory
    fresh = File.join(@base, "fresh-output")
    Dir.mkdir(fresh)
    output = ModuleReplay.local_replay_output(TARGET, source: @export_path, output_root: fresh)
    assert_equal File.join(fresh, TARGET), output

    File.write(File.join(fresh, "stale"), "do not overwrite")
    assert_raises(RuntimeError) do
      ModuleReplay.local_replay_output(TARGET, source: @export_path, output_root: fresh)
    end

    outside = Dir.mktmpdir("verified-replay-outside-")
    assert_raises(RuntimeError) do
      ModuleReplay.local_replay_output(TARGET, source: @export_path, output_root: outside)
    end
  ensure
    FileUtils.remove_entry(outside) if outside && File.directory?(outside)
  end

  def test_bootstraps_tmp_in_a_clean_checkout_without_following_redirects
    clean_root = File.join(@base, "clean-checkout")
    Dir.mkdir(clean_root)
    expected = File.join(clean_root, "tmp")
    refute File.exist?(expected)
    assert_equal expected, VerifiedReplay.ensure_safe_tmp_root!(root: clean_root)
    assert File.directory?(expected)
    assert_equal expected, VerifiedReplay.ensure_safe_tmp_root!(root: clean_root)

    file_root = File.join(@base, "tmp-is-file")
    Dir.mkdir(file_root)
    File.write(File.join(file_root, "tmp"), "not a directory")
    assert_raises(VerifiedReplay::Error) { VerifiedReplay.ensure_safe_tmp_root!(root: file_root) }
  end

  def test_rejects_tmp_redirect_when_symlink_or_junction_creation_is_available
    link_root = File.join(@base, "redirected-checkout")
    Dir.mkdir(link_root)
    redirect = File.join(@base, "redirect-target")
    Dir.mkdir(redirect)
    junction = File.join(link_root, "tmp")
    created = false
    used_junction = false

    begin
      begin
        File.symlink(redirect, junction)
        created = true
      rescue Errno::EACCES, Errno::EPERM, NotImplementedError => symlink_error
        unless windows?
          skip "symlink creation unavailable outside Windows; junction fallback is not supported: #{symlink_error.message}"
        end
        # On this Windows account, a private native junction replaces the denied symlink.
        begin
          create_junction(junction, redirect)
          created = true
          used_junction = true
        rescue JunctionUnavailable => junction_error
          skip "both symlink and native junction creation are unavailable: #{symlink_error.message}; #{junction_error.message}"
        end
      end

      via = used_junction ? "native directory junction fallback" : "filesystem symlink"
      assert_equal File.realpath(redirect), File.realpath(junction), "#{via} must redirect to the private target"
      error = assert_raises(VerifiedReplay::Error, "must reject #{via}") do
        VerifiedReplay.ensure_safe_tmp_root!(root: link_root)
      end
      assert_match(/refusing symlink or redirected tmp root|refusing redirected tmp root/, error.message)
    ensure
      if used_junction && created
        remove_private_junction(junction, redirect)
      elsif created
        expected_parent = File.expand_path(@base) + File::SEPARATOR
        raise "symlink cleanup escaped test directory" unless File.expand_path(junction).start_with?(expected_parent)
        File.unlink(junction)
      end
    end
  end

  def write_fixture_export(path, target, names)
    entries = names.map do |name|
      [target, { "name" => name, "kind" => "axiom", "levels" => [], "type" => ["sort", 1],
                 "body" => nil, "deps" => [], "hint" => 0, "nodes" => [], "unsafe" => false,
                 "partial" => false, "details" => {}, "visibility" => "axiom", "origin" => 0,
                 "importedOrigin" => 0 }]
    end
    File.write(path, entries.map { |entry| JSON.generate(entry) }.join("\n") + "\n")
    header = <<~HEADER
      MODULES #{JSON.generate([target])}
      ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
      EFFECTIVE #{JSON.generate([[target, [true, false]]])}
      IMODULES #{JSON.generate([target])}
      EDGES #{JSON.generate([target, []])}
      SURFACE #{JSON.generate([target, names.map { |name| [name, "axiom"] }])}
      EXPORTED #{entries.size}
    HEADER
    ModuleExport.save_header(path, header)
  end

  private

  def windows?
    RbConfig::CONFIG.fetch("host_os").match?(/mswin|mingw|cygwin/i)
  end

  def create_junction(link, target)
    ps_path = ENV["WINDIR"] && File.join(ENV.fetch("WINDIR"), "System32", "WindowsPowerShell", "v1.0", "powershell.exe")
    powershell = ps_path && File.file?(ps_path) ? ps_path : "powershell.exe"
    escape = ->(value) { value.gsub("'", "''") }
    command = "$ErrorActionPreference='Stop'; New-Item -ItemType Junction -Path '#{escape.call(link)}' -Target '#{escape.call(target)}' | Out-Null"
    output, error, status = Open3.capture3(powershell, "-NoProfile", "-NonInteractive", "-Command", command)
    raise JunctionUnavailable, "PowerShell could not create junction (#{status.exitstatus}): #{output} #{error}" unless status.success?
    raise JunctionUnavailable, "PowerShell did not create junction" unless File.directory?(link)
  rescue Errno::ENOENT => error
    raise JunctionUnavailable, "PowerShell is unavailable: #{error.message}"
  rescue SystemCallError => error
    raise JunctionUnavailable, "native junction creation failed: #{error.message}"
  end

  def remove_private_junction(link, target)
    expected_parent = File.expand_path(@base) + File::SEPARATOR
    full_link = File.expand_path(link)
    full_target = File.expand_path(target)
    raise "junction cleanup escaped test directory" unless full_link.start_with?(expected_parent) && full_target.start_with?(expected_parent)
    raise "junction target changed before cleanup" unless File.realpath(link) == File.realpath(target)

    # Dir.rmdir removes this private reparse point itself; it does not recurse into target.
    Dir.rmdir(link)
  end
end
