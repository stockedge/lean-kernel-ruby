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

  def test_slow_only_keeps_long_scope_and_periodic_stack_with_rss
    log = StringIO.new
    replay_class = Class.new(ReplayProfile::InstrumentedReplay) do
      private

      def replay(entry)
        profile_scope("fixture-slow", entry.fetch("name")) do
          sleep 0.25 if entry.fetch("name") == "Slow"
          super
        end
      end
    end
    sampler = -> { [80 * 1024 * 1024, 72 * 1024 * 1024] }
    replay_class.new([row("Slow", "axiom", sort(1))], profile_io: log,
                     slow_only: 0.1, stack_interval: 0.1, memory_sampler: sampler).run(roots: ["Slow"])

    events = log.string.lines.map { |line| JSON.parse(line) }
    scopes = events.select { |event| %w[start finish].include?(event.fetch("event")) }
    assert_equal %w[start finish], scopes.map { |event| event.fetch("event") }
    assert_equal ["Slow", "Slow"], scopes.map { |event| event.fetch("name") }
    assert scopes.first.fetch("late")
    trace = events.find { |event| event.fetch("event") == "threadBacktrace" }
    refute_nil trace
    assert_equal 72 * 1024 * 1024, trace.fetch("currentRssBytes")
    assert_equal 80 * 1024 * 1024, trace.fetch("peakRssBytes")
  end

  def test_rss_ceiling_stops_only_this_replay_with_incomplete_status_and_cleans_watcher
    log = StringIO.new
    sampler = -> { [12 * 1024 * 1024, 10 * 1024 * 1024] }
    replay = ReplayProfile::InstrumentedReplay.new(
      [row("Large", "axiom", sort(1))], profile_io: log,
      max_rss_mib: 1, memory_interval: 0.1, memory_sampler: sampler
    )

    error = assert_raises(ReplayProfile::RssLimitExceeded) { replay.run(roots: ["Large"]) }
    assert_equal 10 * 1024 * 1024, error.current_rss_bytes
    assert_equal 1 * 1024 * 1024, error.limit_bytes
    assert_nil replay.instance_variable_get(:@profile_watcher)
    events = log.string.lines.map { |line| JSON.parse(line) }
    assert events.any? { |event| event["event"] == "memoryLimit" && event["status"] == "incomplete" }
  end

  def test_memory_polling_does_not_raise_stack_trace_frequency
    log = StringIO.new
    replay_class = Class.new(ReplayProfile::InstrumentedReplay) do
      private

      def replay(entry)
        profile_scope("fixture-slow", entry.fetch("name")) do
          sleep 0.3
          super
        end
      end
    end
    sampler = -> { [50 * 1024 * 1024, 40 * 1024 * 1024] }
    replay_class.new([row("Slow", "axiom", sort(1))], profile_io: log,
                     slow_only: 0.05, stack_interval: 0.6,
                     max_rss_mib: 100, memory_interval: 0.1, memory_sampler: sampler).run(roots: ["Slow"])

    events = log.string.lines.map { |line| JSON.parse(line) }
    assert events.any? { |event| event["event"] == "finish" && event["kind"] == "fixture-slow" }
    refute events.any? { |event| event["event"] == "threadBacktrace" }
  end

  def test_rss_sampler_does_not_replace_an_unrelated_replay_failure
    sampler = -> { [100, 100] }
    bad = row("BadRss", "definition", sort(1), sort(1)).merge("group" => ["BadRss"])
    replay = ReplayProfile::InstrumentedReplay.new([bad], max_rss_mib: 1, memory_sampler: sampler)

    results = replay.run(roots: ["BadRss"])
    assert_equal "failed", results.fetch("BadRss").first
    assert_includes results.fetch("BadRss").last, "inferred"
  end

  def test_requested_rss_limit_fails_closed_when_sampler_has_no_rss_value
    replay = ReplayProfile::InstrumentedReplay.new(
      [row("NoRss", "axiom", sort(1))], max_rss_mib: 1,
      memory_sampler: -> { [0, 0] }
    )

    error = assert_raises(ReplayProfile::RssLimitUnavailable) { replay.run(roots: ["NoRss"]) }
    assert_includes error.message, "cannot be enforced"
    assert_nil replay.instance_variable_get(:@profile_watcher)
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

      process_memory = MiniLean::ProcessMemory
      original_sample = process_memory.method(:sample)
      process_memory.define_singleton_method(:sample) { [8 * 1024 * 1024, 7 * 1024 * 1024] }
      begin
        output, = capture_io do
          @limited_status = ReplayProfile.run(
            ["--from-export=#{export}", "--steps=1000", "--only=ProfileA", "--max-rss-mib=1", target]
          )
        end
      ensure
        process_memory.define_singleton_method(:sample, original_sample)
      end
      assert_equal 75, @limited_status
      incomplete = JSON.parse(output)
      assert_equal "incomplete", incomplete.fetch("status")
      assert_equal "max-rss-exceeded", incomplete.fetch("reason")
      assert_equal 0, incomplete.fetch("declarationsCompleted")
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
