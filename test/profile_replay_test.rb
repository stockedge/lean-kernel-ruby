# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require "tmpdir"
require "open3"
require "rbconfig"
require_relative "../tools/profile_replay"

class ProfileReplayTest < Minitest::Test
  def test_profiles_declaration_and_check_before_work_and_reports_elapsed_gc
    log = StringIO.new
    entries = [
      row("A", "axiom", sort(1)),
      row("B", "definition", sort(1), const("A"), ["A"]).merge("group" => ["B"])
    ]
    replay = ReplayProfile::InstrumentedReplay.new(entries, profile_io: log)

    assert_equal({ "assumed" => 1, "checked" => 1 }, replay.run(roots: ["B"]).values.map(&:first).tally)
    events = log.string.lines.map { |line| JSON.parse(line) }
    starts = events.select { |event| event.fetch("event") == "start" }
    finishes = events.select { |event| event.fetch("event") == "finish" }

    assert_equal ["B", "A", "A", "B"], starts.map { |event| event.fetch("name") }
    assert_equal ["declaration", "declaration", "check", "check"], starts.map { |event| event.fetch("kind") }
    assert_equal ["A", "A", "B", "B"], finishes.map { |event| event.fetch("name") }
    finishes.each do |event|
      assert_operator event.fetch("elapsedSeconds"), :>=, 0
      assert_operator event.fetch("gcCount"), :>=, 0
      assert_operator event.fetch("allocatedObjects"), :>=, 0
      assert event.key?("liveSlotsDelta")
    end
  end

  def test_failed_check_keeps_failure_status_and_closes_profile_scopes
    log = StringIO.new
    bad = row("Bad", "definition", sort(1), sort(1)).merge("group" => ["Bad"])
    results = ReplayProfile::InstrumentedReplay.new([bad], profile_io: log).run(roots: ["Bad"])

    assert_equal "failed", results.fetch("Bad").first
    assert_includes results.fetch("Bad").last, "inferred"
    events = log.string.lines.map { |line| JSON.parse(line) }
    assert_equal ["start", "start", "finish", "finish"], events.map { |event| event.fetch("event") }
    assert_equal "raised", events.last.fetch("status")
    assert_equal "Bad", events.last.fetch("name")
  end

  def test_optional_watcher_reports_bounded_main_thread_backtrace
    log = StringIO.new
    replay_class = Class.new(ReplayProfile::InstrumentedReplay) do
      private

      def install_value(entry)
        sleep 1.2
        super
      end
    end
    good = row("Slow", "axiom", sort(1))
    replay_class.new([good], profile_io: log, stack_interval: 0.1).run(roots: ["Slow"])

    trace = log.string.lines.map { |line| JSON.parse(line) }.find { |event| event["event"] == "threadBacktrace" }
    refute_nil trace
    assert_equal "Slow", trace.fetch("active")
    assert_operator trace.fetch("frames").length, :<=, ReplayProfile::InstrumentedReplay::MAX_BACKTRACE_FRAMES
  end

  def test_standalone_cli_reads_existing_export_without_creating_evidence_files
    Dir.mktmpdir("profile-replay-") do |directory|
      target = "Init.ProfileReplayFixture"
      entry = row("ProfileA", "axiom", sort(1))
      export = File.join(directory, "modules.jsonl")
      File.write(export, JSON.generate([target, entry]) + "\n")
      header = <<~HEADER
        MODULES #{JSON.generate([target])}
        ROOTS #{JSON.generate([[target, [true, [false, false]]]])}
        EFFECTIVE #{JSON.generate([[target, [true, false]]])}
        IMODULES #{JSON.generate([target])}
        EDGES #{JSON.generate([target, []])}
        SURFACE #{JSON.generate([target, [["ProfileA", "axiom"]]])}
        EXPORTED 1
      HEADER
      ModuleExport.save_header(export, header)

      project = File.expand_path("..", __dir__)
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(project, "tools", "profile_replay.rb"),
        "--from-export=#{export}", "--steps=1000", "--only=ProfileA", target,
        chdir: project
      )

      assert status.success?, "#{stdout}\n#{stderr}"
      assert_equal({ "profileOnly" => true, "target" => target, "declarations" => 1,
                     "counts" => { "assumed" => 1 } }, JSON.parse(stdout))
      assert_includes stderr, '"name":"ProfileA"'
      assert_equal ["modules.jsonl", "modules.jsonl.header"], Dir.children(directory).sort
    end
  end

  private

  def row(name, kind, type, body = nil, deps = [])
    { "name" => name, "kind" => kind, "levels" => [], "type" => type, "body" => body,
      "deps" => deps, "nodes" => [], "hint" => 0, "unsafe" => false, "partial" => false, "details" => {},
      "group" => kind == "axiom" ? nil : [name], "visibility" => kind == "axiom" ? "axiom" : "full",
      "origin" => 0, "importedOrigin" => 0 }
  end

  def sort(level) = ["sort", level]
  def const(name) = ["const", name, []]
end
