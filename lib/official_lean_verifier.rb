# frozen_string_literal: true

require "json"
require "open3"
require "tempfile"

module MiniLean
  # Cross-checks a completed tagged term through a JSON-only Lean 4.37.1 bridge.
  class OfficialLeanVerifier
    Result = Struct.new(:status, :message, keyword_init: true)

    def initialize(lean_command: "lean", script_path: File.expand_path("../tools/verify_elaboration.lean", __dir__))
      @lean_command = lean_command
      @script_path = script_path
    end

    def verify(term:, type:)
      verify_many([{ term: term, type: type }]).first
    end

    def verify_many(cases)
      version, version_status = Open3.capture2e(@lean_command, "--version")
      unavailable = ->(message) { return Array.new(cases.length) { Result.new(status: :unavailable, message: message) } }
      return unavailable.call("Lean executable was not found") unless version_status.success?
      unless version.match?(/Lean \(version 4\.37\.1(?:[, )])/)
        return unavailable.call("Lean 4.37.1 is required")
      end

      payload = JSON.generate(cases: cases)
      Tempfile.create(["mini-lean-verify-", ".json"]) do |file|
        file.write(payload)
        file.flush
        output, status = Open3.capture2e(@lean_command, "--run", @script_path, file.path)
        unless status.success?
          return unavailable.call("Lean verifier process failed")
        end
        line = output.lines.reverse.find { |candidate| candidate.lstrip.start_with?("{") }
        return unavailable.call("Lean verifier returned no structured result") unless line
        response = JSON.parse(line)
        results = response.fetch("results")
        return unavailable.call("Lean verifier returned the wrong result count") unless results.length == cases.length
        results.map do |row|
          Result.new(status: row.fetch("ok") ? :accepted : :rejected, message: row.fetch("message"))
        end
      rescue JSON::ParserError, KeyError
        unavailable.call("Lean verifier returned malformed JSON")
      end
    rescue Errno::ENOENT
      Array.new(cases.length) { Result.new(status: :unavailable, message: "Lean executable was not found") }
    end
  end
end
