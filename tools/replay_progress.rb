# frozen_string_literal: true

require "json"
require_relative "module_replay"

module ReplayProgress
  ACCEPTED = %w[checked assumed generated primitive].freeze

  class Auditor
    def initialize(entries)
      @entries = entries.to_h { |entry| [entry.fetch("name"), entry] }
      raise ArgumentError, "duplicate expected declaration names" unless @entries.size == entries.size
    end

    def audit(data, live: false, replay_results: nil, progress_mtime: nil, result_mtime: nil)
      raise ArgumentError, "progress data must be a String" unless data.is_a?(String)
      # In live mode, cut the unfinished record at the byte boundary before
      # decoding. A writer may stop in the middle of a multibyte UTF-8 code
      # point; bytes in that ignored tail are not evidence and must not make
      # the complete prefix look malformed.
      bytes = data.b
      tail_ignored = false
      if live && !bytes.empty? && !bytes.end_with?("\n".b)
        boundary = bytes.rindex("\n".b)
        bytes = boundary ? bytes.byteslice(0, boundary + 1) : "".b
        tail_ignored = true
      end

      text = bytes.dup.force_encoding(Encoding::UTF_8)
      valid_encoding = text.valid_encoding?
      invalid_rows = []
      if !valid_encoding
        invalid_rows << { "line" => 0, "error" => "progress log is not valid UTF-8" }
        text = text.scrub
      end

      if !live && (text.empty? || !text.end_with?("\n"))
        invalid_rows << { "line" => nil, "error" => "terminal progress log must end with a newline" }
        boundary = text.rindex("\n")
        text = boundary ? text[0..boundary] : ""
      end

      outcomes = {}
      duplicates = []
      line_number = 0
      text.each_line do |line|
        line_number += 1
        next if line == "\n" || line == "\r\n"
        begin
          row = JSON.parse(line, allow_duplicate_key: false)
          raise ArgumentError, "row must be an array" unless row.is_a?(Array)
          raise ArgumentError, "row needs a declaration name and outcome" unless row.length >= 2
          name = row[0]
          raise ArgumentError, "declaration name must be a nonempty String" unless name.is_a?(String) && !name.empty?
          raise ArgumentError, "duplicate declaration outcome: #{name}" if outcomes.key?(name)
          entry = @entries[name]
          raise ArgumentError, "unknown declaration: #{name}" unless entry
          outcome = row.drop(1)
          ModuleReplay.validate_replay_outcome!(entry, outcome, allow_failures: true)
          outcomes[name] = outcome
        rescue JSON::ParserError, ArgumentError, RuntimeError => error
          name = row[0] if defined?(row) && row.is_a?(Array)
          duplicates << name if error.message.start_with?("duplicate declaration outcome:")
          invalid_rows << { "line" => line_number, "error" => error.message }
        ensure
          row = nil
        end
      end

      expected = @entries.keys.sort
      missing = expected - outcomes.keys
      counts = Hash.new(0)
      failed = {}
      blocked = {}
      outcomes.each do |name, outcome|
        counts[outcome.first] += 1
        failed[name] = outcome.drop(1) if outcome.first == "failed"
        blocked[name] = outcome.drop(1) if outcome.first == "blocked"
      end
      progress_complete = missing.empty? && duplicates.empty? && invalid_rows.empty? && outcomes.size == expected.size
      result_audit = audit_terminal_result(replay_results, outcomes, expected, progress_mtime, result_mtime)
      records_consistent = !live && progress_complete && failed.empty? && blocked.empty? &&
                           result_audit.fetch("recordsConsistent")

      {
        "mode" => live ? "live" : "terminal",
        "expectedCount" => expected.size,
        "outcomeCount" => outcomes.size,
        "counts" => counts.sort.to_h,
        "checkedNames" => outcomes.filter_map { |name, row| name if row.first == "checked" }.sort,
        "assumedNames" => outcomes.filter_map { |name, row| name if row.first == "assumed" }.sort,
        "generatedNames" => outcomes.filter_map { |name, row| name if row.first == "generated" }.sort,
        "primitiveNames" => outcomes.filter_map { |name, row| name if row.first == "primitive" }.sort,
        "failed" => failed.sort.to_h,
        "blocked" => blocked.sort.to_h,
        "missing" => missing,
        "duplicates" => duplicates.uniq.sort,
        "invalidRows" => invalid_rows,
        "ignoredIncompleteTail" => tail_ignored,
        "progressComplete" => progress_complete,
        "terminalResult" => result_audit,
        "replayRecordsConsistent" => records_consistent
      }
    end

    private

    def audit_terminal_result(replay_results, progress_outcomes, expected, progress_mtime, result_mtime)
      unless replay_results.is_a?(Hash)
        return { "present" => false, "valid" => false, "fresh" => false,
                 "matchesProgress" => false, "recordsConsistent" => false }
      end

      valid = begin
        ModuleReplay.validate_replay_results!(replay_results, @entries.values, allow_failures: true)
        replay_results.keys.sort == expected
      rescue StandardError
        false
      end
      fresh = progress_mtime && result_mtime && result_mtime >= progress_mtime
      matches = replay_results == progress_outcomes
      accepted = replay_results.values.all? do |outcome|
        outcome.is_a?(Array) && !outcome.empty? && ACCEPTED.include?(outcome.first)
      end
      consistent = valid && fresh && matches && accepted
      { "present" => true, "valid" => valid, "fresh" => !!fresh,
        "matchesProgress" => matches, "recordsConsistent" => !!consistent }
    end
  end

  module_function

  def run(argv)
    options = {}
    live = false
    argv.each do |argument|
      if argument == "--live"
        live = true
      elsif (match = /\A--([^=]+)=(.*)\z/.match(argument))
        key = match[1].tr("-", "_").to_sym
        raise ArgumentError, "unknown option #{match[1]}" unless %i[from_export target progress result].include?(key)
        options[key] = match[2]
      elsif argument == "--help"
        puts "usage: ruby tools/replay_progress.rb --from-export=PATH --target=Init.Name [--progress=PATH] [--result=PATH] [--live]"
        return 0
      else
        raise ArgumentError, "unknown argument #{argument.inspect}"
      end
    end
    export_path = options.fetch(:from_export) { raise ArgumentError, "--from-export is required" }
    target = options.fetch(:target) { raise ArgumentError, "--target is required" }
    rows = ModuleReplay.read_existing_export(export_path, target: target)
    entries = ModuleReplay.merge_modules(rows)
    progress_path = options[:progress] || File.join("tmp", "replay-existing", target, "progress.jsonl")
    result_path = options[:result] || File.join(File.dirname(progress_path), "replay.json")
    raise ArgumentError, "progress file does not exist: #{progress_path}" unless File.file?(progress_path)
    data = File.binread(progress_path)
    replay_results = nil
    result_mtime = nil
    unless live
      if File.file?(result_path)
        replay_results = JSON.parse(File.read(result_path, encoding: Encoding::UTF_8), allow_duplicate_key: false)
        result_mtime = File.stat(result_path).mtime
      end
    end
    report = Auditor.new(entries).audit(data, live: live, replay_results: replay_results,
                                        progress_mtime: File.stat(progress_path).mtime, result_mtime: result_mtime)
    report["target"] = target
    report["progressPath"] = File.expand_path(progress_path)
    report["resultPath"] = File.expand_path(result_path) unless live
    puts JSON.pretty_generate(report)
    live || report.fetch("replayRecordsConsistent") ? 0 : 1
  rescue JSON::ParserError, ArgumentError, RuntimeError, SystemCallError => error
    warn "replay progress audit failed: #{error.message}"
    2
  end
end

exit ReplayProgress.run(ARGV) if $PROGRAM_NAME == __FILE__
