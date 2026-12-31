# frozen_string_literal: true

require "minitest/autorun"
require "json"
require_relative "../tools/replay_progress"

class ReplayProgressTest < Minitest::Test
  def auditor
    entries = [
      { "name" => "Axiom", "kind" => "axiom" },
      { "name" => "Def", "kind" => "definition", "unsafe" => false, "partial" => false },
      { "name" => "Ctor", "kind" => "constructor" },
      { "name" => "Fail", "kind" => "theorem" },
      { "name" => "Blocked", "kind" => "theorem" }
    ]
    ReplayProgress::Auditor.new(entries)
  end

  def jsonl(*rows, newline: true)
    text = rows.map { |row| JSON.generate(row) }.join("\n")
    newline ? "#{text}\n" : text
  end

  def test_record_consistency_rejects_failed_or_blocked_outcomes
    outcomes = {
      "Axiom" => ["assumed"], "Def" => ["checked"], "Ctor" => ["generated"],
      "Fail" => ["failed", "missing body"], "Blocked" => ["blocked", "Fail", "failed"]
    }
    log = outcomes.map { |name, outcome| [name, *outcome] }
    progress = jsonl(*log)
    report = auditor.audit(progress, replay_results: outcomes, progress_mtime: Time.at(10), result_mtime: Time.at(11))

    assert_equal 1, report.fetch("counts").fetch("checked")
    assert_equal ["Axiom"], report.fetch("assumedNames")
    assert_equal ["Ctor"], report.fetch("generatedNames")
    assert_equal({ "Fail" => ["missing body"] }, report.fetch("failed"))
    assert_equal({ "Blocked" => ["Fail", "failed"] }, report.fetch("blocked"))
    assert_equal true, report.fetch("progressComplete")
    assert_equal false, report.fetch("replayRecordsConsistent")
  end

  def test_success_needs_all_valid_progress_rows_and_fresh_matching_terminal_json
    outcomes = { "Axiom" => ["assumed"], "Def" => ["checked"], "Ctor" => ["generated"],
                 "Fail" => ["checked"], "Blocked" => ["checked"] }
    progress = jsonl(*outcomes.map { |name, outcome| [name, *outcome] })
    report = auditor.audit(progress, replay_results: outcomes, progress_mtime: Time.at(10), result_mtime: Time.at(11))

    assert_equal true, report.fetch("progressComplete")
    assert_equal true, report.fetch("terminalResult").fetch("matchesProgress")
    assert_equal true, report.fetch("replayRecordsConsistent")

    stale = auditor.audit(progress, replay_results: outcomes, progress_mtime: Time.at(11), result_mtime: Time.at(10))
    assert_equal false, stale.fetch("terminalResult").fetch("fresh")
    assert_equal false, stale.fetch("replayRecordsConsistent")

    bare_progress = auditor.audit(progress)
    assert_equal true, bare_progress.fetch("progressComplete")
    assert_equal false, bare_progress.fetch("replayRecordsConsistent")
  end

  def test_live_mode_ignores_incomplete_tail_and_never_declares_terminal_success
    report = auditor.audit(jsonl(["Axiom", "assumed"]) + '["Def","checked"', live: true)

    assert_equal true, report.fetch("ignoredIncompleteTail")
    assert_equal ["Blocked", "Ctor", "Def", "Fail"], report.fetch("missing")
    assert_equal false, report.fetch("replayRecordsConsistent")
    assert_empty report.fetch("invalidRows")
  end

  def test_terminal_mode_rejects_incomplete_tail_and_reports_missing_duplicate_and_bad_status
    text = jsonl(["Axiom", "assumed"], ["Axiom", "assumed"], ["Def", "unknown"], ["Outside", "checked"], newline: false)
    report = auditor.audit(text)

    assert_equal ["Axiom"], report.fetch("duplicates")
    assert_includes report.fetch("missing"), "Def"
    assert_includes report.fetch("missing"), "Ctor"
    assert_operator report.fetch("invalidRows").length, :>=, 3
    assert_equal false, report.fetch("progressComplete")
  end

  def test_live_partial_json_row_is_ignored_even_when_it_looks_like_an_outcome
    report = auditor.audit(jsonl(["Axiom", "assumed"], ["Def", "checked"], newline: false), live: true)

    assert_equal ["Blocked", "Ctor", "Def", "Fail"], report.fetch("missing")
    assert_equal true, report.fetch("ignoredIncompleteTail")
    assert_equal false, report.fetch("progressComplete")
  end

  def test_live_truncated_utf8_in_ignored_tail_does_not_poison_complete_prefix
    # The trailing record ends partway through a Japanese UTF-8 character.
    data = jsonl(["Axiom", "assumed"]).b + '["Def","checked","'.b + "\xE3\x81".b
    report = auditor.audit(data, live: true)

    assert_equal ["Axiom"], report.fetch("assumedNames")
    assert_equal ["Blocked", "Ctor", "Def", "Fail"], report.fetch("missing")
    assert_equal true, report.fetch("ignoredIncompleteTail")
    assert_empty report.fetch("invalidRows")
    assert_equal false, report.fetch("progressComplete")
  end

  def test_live_invalid_utf8_in_a_complete_record_is_still_rejected
    data = '["Axiom","assumed"'.b + "\xE3\x81".b + "\n".b
    report = auditor.audit(data, live: true)

    assert_equal false, report.fetch("progressComplete")
    assert_operator report.fetch("invalidRows").length, :>=, 1
    assert report.fetch("invalidRows").any? { |row| row.fetch("error").include?("not valid UTF-8") }
  end

  def test_extra_progress_fields_are_rejected_including_invalid_status_with_extra_data
    report = auditor.audit(jsonl(["Axiom", "assumed", "unexpected"],
                                 ["Def", "not-a-status", "ignored"],
                                 ["Ctor", "generated"], ["Fail", "checked"], ["Blocked", "checked"]))

    assert_equal false, report.fetch("progressComplete")
    assert_equal 2, report.fetch("invalidRows").length
    assert report.fetch("invalidRows").all? { |row| row.fetch("error").include?("outcome mismatch") }
  end

  def test_malformed_progress_rows_cannot_contribute_to_completion
    report = auditor.audit(jsonl({ "Axiom" => "assumed" }, ["", "assumed"], ["Def"],
                                 ["Ctor", "generated"], ["Fail", "checked"], ["Blocked", "checked"]))

    assert_equal false, report.fetch("progressComplete")
    assert_equal 3, report.fetch("invalidRows").length
    assert_includes report.fetch("missing"), "Axiom"
    assert_includes report.fetch("missing"), "Def"
  end

  def test_duplicate_keys_in_result_objects_are_rejected
    json = '{"Axiom":["checked"],"Axiom":["assumed"]}'
    error = assert_raises(JSON::ParserError) do
      JSON.parse(json, allow_duplicate_key: false)
    end
    assert_includes error.message, "duplicate key \"Axiom\""
  end
end
