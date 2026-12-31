# frozen_string_literal: true

require "digest/sha2"
require "json"
require "optparse"
require_relative "module_replay"

module FullReplayAudit
  class UniqueObject < Hash
    def []=(key, value)
      raise ArgumentError, "duplicate JSON object key: #{key}" if key?(key)

      super
    end
  end

  def self.audit(report_path, export_path:, target:)
    report_path = checked_file(report_path, "replay report")
    export_path = checked_file(export_path, "immutable export")
    rows = ModuleReplay.read_existing_export(export_path, target: target)
    entries = ModuleReplay.merge_modules(rows)
    results = JSON.parse(File.read(report_path, encoding: "UTF-8"), object_class: UniqueObject,
                         allow_duplicate_key: false)
    raise "replay report must be a JSON object" unless results.is_a?(Hash)

    expected = entries.map { |entry| entry.fetch("name") }.sort
    reported = results.keys.sort
    unless reported == expected
      missing = expected - reported
      unexpected = reported - expected
      raise "replay coverage mismatch: missing #{missing.first(10).join(', ')}; unexpected #{unexpected.first(10).join(', ')}"
    end

    # Current kind-specific validation checks exact status and detail shape.
    # A final --all report must also contain no failed/blocked outcomes.
    ModuleReplay.validate_replay_results!(results, entries)
    counts = results.values.map(&:first).tally.sort.to_h
    {
      "auditVersion" => 1,
      "target" => target,
      "evidenceType" => "replay result artifact",
      "resultArtifactOnly" => true,
      "reportProvenanceVerified" => false,
      "replayedByAudit" => false,
      "currentOutcomeValidation" => true,
      "fullExportCoverage" => true,
      "declarationCount" => expected.size,
      "resultCount" => results.size,
      "statusCounts" => counts,
      "exportSha256" => Digest::SHA256.file(export_path).hexdigest,
      "reportSha256" => Digest::SHA256.file(report_path).hexdigest
    }
  end

  def self.checked_file(path, label)
    absolute = File.expand_path(path)
    raise "refusing symlink #{label}: #{absolute}" if File.symlink?(absolute)
    raise "#{label} is not a regular file: #{absolute}" unless File.file?(absolute)

    absolute
  end
  private_class_method :checked_file
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  report = nil
  export = nil
  target = nil
  OptionParser.new do |options|
    options.banner = "Usage: ruby tools/audit_full_replay.rb --report=REPLAY.json --from-export=MODULES.jsonl --target=MODULE"
    options.on("--report=PATH", String) { |path| report = path }
    options.on("--from-export=PATH", String) { |path| export = path }
    options.on("--target=MODULE", String) { |name| target = name }
  end.parse!

  abort "--report is required" unless report
  abort "--from-export is required" unless export
  abort "--target is required" unless target
  begin
    puts JSON.pretty_generate(FullReplayAudit.audit(report, export_path: export, target: target))
  rescue ArgumentError, JSON::ParserError, RuntimeError, SystemCallError, KeyError => error
    abort "FULL REPLAY AUDIT FAILED: #{error.message}"
  end
end
