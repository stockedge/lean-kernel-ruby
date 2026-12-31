# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require_relative "../tools/audit_full_replay"

class AuditFullReplayTest < Minitest::Test
  TARGET = "Init.AuditFullReplayFixture"

  def setup
    @directory = Dir.mktmpdir("audit-full-replay-")
    @export_path = File.join(@directory, "modules.jsonl")
    @report_path = File.join(@directory, "replay.json")
    @entries = [row("fixtureAx", "axiom", ["sort", 1]), row("fixtureThm", "theorem", ["sort", 1])]
    write_export
    write_report("fixtureAx" => ["assumed"], "fixtureThm" => ["checked"])
  end

  def teardown
    FileUtils.remove_entry(@directory) if @directory && File.directory?(@directory)
  end

  def test_audits_historical_report_against_exact_export_and_current_outcomes
    result = audit
    assert_equal "replay result artifact", result.fetch("evidenceType")
    assert_equal true, result.fetch("resultArtifactOnly")
    refute result.key?("historicalSourceCommit")
    assert_equal false, result.fetch("reportProvenanceVerified")
    assert_equal false, result.fetch("replayedByAudit")
    assert_equal true, result.fetch("fullExportCoverage")
    assert_equal 2, result.fetch("declarationCount")
    assert_equal({ "assumed" => 1, "checked" => 1 }, result.fetch("statusCounts"))
  end

  def test_rejects_missing_or_unexpected_report_names
    write_report("fixtureAx" => ["assumed"])
    error = assert_raises(RuntimeError) { audit }
    assert_match(/coverage mismatch: missing fixtureThm/, error.message)

    write_report("fixtureAx" => ["assumed"], "fixtureThm" => ["checked"], "unknown" => ["checked"])
    error = assert_raises(RuntimeError) { audit }
    assert_match(/coverage mismatch:.*unexpected unknown/, error.message)
  end

  def test_current_kind_specific_outcome_validation_rejects_bad_status_details
    write_report("fixtureAx" => ["checked"], "fixtureThm" => ["checked"])
    assert_raises(RuntimeError) { audit }
    write_report("fixtureAx" => ["assumed", "unsafe"], "fixtureThm" => ["checked"])
    assert_raises(RuntimeError) { audit }
  end

  def test_rejects_trailing_fields_even_when_the_status_itself_is_valid
    write_report("fixtureAx" => ["assumed", "extra"], "fixtureThm" => ["checked"])
    assert_raises(RuntimeError) { audit }

    write_report("fixtureAx" => ["assumed"], "fixtureThm" => ["checked", "extra"])
    assert_raises(RuntimeError) { audit }
  end

  def test_rejects_non_array_and_empty_outcomes
    write_report("fixtureAx" => "assumed", "fixtureThm" => ["checked"])
    assert_raises(RuntimeError) { audit }

    write_report("fixtureAx" => [], "fixtureThm" => ["checked"])
    assert_raises(RuntimeError) { audit }
  end

  def test_final_full_report_rejects_failed_outcomes
    write_report("fixtureAx" => ["failed", "missing axiom"], "fixtureThm" => ["checked"])
    assert_raises(RuntimeError) { audit }
  end

  def test_duplicate_json_keys_and_nonfile_inputs_are_rejected
    File.write(@report_path, '{"fixtureAx":["assumed"],"fixtureAx":["assumed"],"fixtureThm":["checked"]}')
    error = assert_raises(JSON::ParserError) { audit }
    assert_match(/duplicate key/, error.message)
    assert_raises(RuntimeError) { FullReplayAudit.audit(@directory, export_path: @export_path, target: TARGET) }
  end

  private

  def audit
    FullReplayAudit.audit(@report_path, export_path: @export_path, target: TARGET)
  end

  def write_report(results)
    File.write(@report_path, JSON.pretty_generate(results))
  end

  def row(name, kind, type)
    { "name" => name, "kind" => kind, "levels" => [], "type" => type, "body" => nil,
      "deps" => [], "hint" => 0, "nodes" => [], "unsafe" => false, "partial" => false,
      "details" => {}, "visibility" => kind == "axiom" ? "axiom" : "full",
      "origin" => 0, "importedOrigin" => 0 }
  end

  def write_export
    pair_rows = @entries.map { |entry| [TARGET, entry] }
    File.write(@export_path, pair_rows.map { |row| JSON.generate(row) }.join("\n") + "\n")
    header = <<~HEADER
      MODULES #{JSON.generate([TARGET])}
      ROOTS #{JSON.generate([[TARGET, [true, [false, false]]]])}
      EFFECTIVE #{JSON.generate([[TARGET, [true, false]]])}
      IMODULES #{JSON.generate([TARGET])}
      EDGES #{JSON.generate([TARGET, []])}
      SURFACE #{JSON.generate([TARGET, @entries.map { |entry| [entry.fetch("name"), entry.fetch("visibility")] }])}
      EXPORTED #{@entries.size}
    HEADER
    ModuleExport.save_header(@export_path, header)
  end
end
