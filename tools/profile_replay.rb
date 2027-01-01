# frozen_string_literal: true

require "json"
require "optparse"
require_relative "module_replay"

module ReplayProfile
  class RssLimitExceeded < StandardError
    attr_reader :current_rss_bytes, :peak_rss_bytes, :limit_bytes

    def initialize(current_rss_bytes, peak_rss_bytes, limit_bytes)
      @current_rss_bytes = current_rss_bytes
      @peak_rss_bytes = peak_rss_bytes
      @limit_bytes = limit_bytes
      super("diagnostic RSS limit exceeded: #{current_rss_bytes} >= #{limit_bytes} bytes")
    end
  end

  class RssLimitUnavailable < StandardError; end

  class InstrumentedReplay < ModuleReplay
    MAX_BACKTRACE_FRAMES = 24
    MAX_ACTIVE_NAMES = 16

    def initialize(entries, profile_io: $stderr, stack_interval: nil, slow_only: nil,
                   max_rss_mib: nil, memory_interval: 1.0, memory_sampler: nil, **options)
      super(entries, **options)
      @profile_io = profile_io
      @stack_interval = stack_interval
      @slow_only = slow_only
      @max_rss_bytes = max_rss_mib && (max_rss_mib * 1024 * 1024)
      @memory_interval = memory_interval
      @memory_sampler = memory_sampler || -> { MiniLean::ProcessMemory.sample }
      @profile_mutex = Mutex.new
      @active_scopes = []
      @profile_watcher = nil
      @rss_limit_triggered = false
    end

    def run(**options, &block)
      start_stack_watcher if @stack_interval || @max_rss_bytes || @slow_only
      super
    rescue Exception => error
      @profile_mutex.synchronize { @main_failure = true } unless rss_abort?(error)
      raise
    ensure
      stop_stack_watcher
    end

    def completed_count = @results.size

    private

    # Emit the declaration name before visiting dependencies or invoking the
    # checker. Nested scopes show dependency work without confusing it with the
    # parent declaration's own checking time.
    def replay(entry)
      profile_scope("declaration", entry.fetch("name")) { super }
    end

    def install_value(entry)
      profile_scope("check", entry.fetch("name")) { super }
    end

    def install_restricted(entry, members, safety)
      profile_scope("check", entry.fetch("name")) { super }
    end

    def install_family(entry)
      profile_scope("check", entry.fetch("name")) { super }
    end

    def profile_scope(kind, name)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      gc_before = gc_snapshot
      raised = nil
      record = { kind: kind, name: name, started: started, logged: false }
      @profile_mutex.synchronize do
        @active_scopes << record
        @active_scopes.shift while @active_scopes.length > MAX_ACTIVE_NAMES
      end
      memory_before = sample_memory(enforce: true)
      @profile_mutex.synchronize do
        if @slow_only.nil?
          emit_locked("start", kind: kind, name: name, **memory_fields(memory_before))
          record[:logged] = true
        end
      end
      result = yield
      sample_memory(enforce: true)
      result
    rescue Exception => error
      raised = error
      @profile_mutex.synchronize { @main_failure = true } unless rss_abort?(error)
      raise
    ensure
      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started if started
      gc_after = gc_snapshot if started
      memory_after = sample_memory(enforce: false) if started
      @profile_mutex.synchronize do
        if started
          if @slow_only.nil? || elapsed >= @slow_only
            unless record[:logged]
              emit_locked("start", kind: kind, name: name, late: true,
                          elapsedAtLogSeconds: elapsed, **memory_fields(memory_after))
            end
            emit_locked("finish", kind: kind, name: name, elapsedSeconds: elapsed,
                        gcCount: gc_after.fetch(:count) - gc_before.fetch(:count),
                        allocatedObjects: gc_after.fetch(:allocated) - gc_before.fetch(:allocated),
                        liveSlotsDelta: gc_after.fetch(:live) - gc_before.fetch(:live),
                        status: result&.first || ("raised" if raised),
                        errorClass: raised&.class&.name, errorMessage: raised&.message&.slice(0, 300),
                        **memory_fields(memory_after))
          end
        end
        @active_scopes.delete(record) if record
      end
    end

    def gc_snapshot
      stats = GC.stat
      { count: stats.fetch(:count), allocated: stats.fetch(:total_allocated_objects),
        live: stats.fetch(:heap_live_slots) }
    end

    def emit_locked(event, **fields)
      @profile_io.puts(JSON.generate({ event: event, monotonicSeconds: Process.clock_gettime(Process::CLOCK_MONOTONIC),
                                       active: @active_scopes.last&.fetch(:name),
                                       activeStack: @active_scopes.last(MAX_ACTIVE_NAMES).map { |scope| scope.fetch(:name) },
                                       **fields }))
      @profile_io.flush
    end

    def start_stack_watcher
      interval = @stack_interval
      main = Thread.main
      @last_stack_sample = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      @profile_watcher = Thread.new do
        loop do
          sleep(@max_rss_bytes ? @memory_interval : (interval || @memory_interval))
          memory = sample_memory(enforce: true)
          next unless @stack_interval || @slow_only

          now = Process.clock_gettime(Process::CLOCK_MONOTONIC)
          next if @stack_interval && now - @last_stack_sample < @stack_interval

          @last_stack_sample = now
          records = @profile_mutex.synchronize { @active_scopes.dup }
          records.select! { |scope| @slow_only.nil? || now - scope.fetch(:started) >= @slow_only }
          next if records.empty?

          frames = main.backtrace || []
          @profile_mutex.synchronize do
            names = records.last(MAX_ACTIVE_NAMES).map { |scope| scope.fetch(:name) }
            emit_locked("threadBacktrace", active: names.last, activeStack: names,
                        frames: frames.first(MAX_BACKTRACE_FRAMES), **memory_fields(memory))
          end
        end
      end
      @profile_watcher.report_on_exception = false
    end

    def stop_stack_watcher
      return unless @profile_watcher

      @profile_watcher.kill
      @profile_watcher.join
      @profile_watcher = nil
    end

    def sample_memory(enforce:)
      peak, current = @memory_sampler.call
      sample = { peakRssBytes: peak, currentRssBytes: current }
      return sample unless enforce && @max_rss_bytes

      if current.zero?
        error = RssLimitUnavailable.new("diagnostic RSS limit cannot be enforced: process RSS unavailable")
        trigger = @profile_mutex.synchronize do
          next false if @rss_limit_triggered || @main_failure

          @rss_limit_triggered = true
          emit_locked("memoryLimitUnavailable", status: "incomplete", reason: "rss-unavailable",
                      **memory_fields(sample), limitRssBytes: @max_rss_bytes)
          true
        end
        Thread.main.raise(error) if trigger && Thread.current != Thread.main
        raise error if trigger
        return sample
      end
      return sample if current < @max_rss_bytes

      error = RssLimitExceeded.new(current, peak, @max_rss_bytes)
      trigger = @profile_mutex.synchronize do
        next false if @rss_limit_triggered || @main_failure

        @rss_limit_triggered = true
        emit_locked("memoryLimit", status: "incomplete", reason: "max-rss-exceeded",
                    **memory_fields(sample), limitRssBytes: @max_rss_bytes)
        true
      end
      Thread.main.raise(error) if trigger && Thread.current != Thread.main
      raise error if trigger

      sample
    end

    def memory_fields(sample)
      sample || { peakRssBytes: nil, currentRssBytes: nil }
    end

    def rss_abort?(error)
      error.is_a?(RssLimitExceeded) || error.is_a?(RssLimitUnavailable)
    end
  end

  module_function

  def run(argv)
    steps = ModuleReplay::DEFAULT_STEPS
    steps_supplied = false
    roots = []
    only_file = nil
    shard = nil
    source = nil
    all = false
    stack_interval = nil
    slow_only = nil
    max_rss_mib = nil
    memory_interval = 1.0
    OptionParser.new do |options|
      options.banner = "Usage: ruby tools/profile_replay.rb --from-export=PATH [--steps=N] (--all | --only=NAME | --only-file=PATH | --root-shard=I/N) MODULE"
      options.on("--steps=N", Integer) { |value| steps = value; steps_supplied = true }
      options.on("--only=NAME", String) { |name| roots << name }
      options.on("--only-file=PATH", String) { |path| only_file = path }
      options.on("--root-shard=INDEX/COUNT", String) do |value|
        match = /\A([1-9][0-9]*)\/([1-9][0-9]*)\z/.match(value)
        raise OptionParser::InvalidArgument, value unless match
        shard = match.captures.map(&:to_i)
      end
      options.on("--from-export=PATH", String) { |path| source = path }
      options.on("--all") { all = true }
      options.on("--profile-stack-interval=SECONDS", Float,
                 "Print a bounded main-thread backtrace at this interval") { |value| stack_interval = value }
      options.on("--slow-only=SECONDS", Float,
                 "Log only scopes at least this long; include periodic stack/RSS samples") { |value| slow_only = value }
      options.on("--max-rss-mib=N", Integer,
                 "Stop this diagnostic with incomplete status at this current RSS limit") { |value| max_rss_mib = value }
      options.on("--profile-memory-interval=SECONDS", Float,
                 "RSS sampling interval (0.1 to 3600 seconds)") { |value| memory_interval = value }
      options.on("--help") { puts options; return 0 }
    end.parse!(argv)

    raise ArgumentError, "--from-export is required; profiling does not launch Lean export" unless source
    raise ArgumentError, "expected one Init, Std or Lean module" unless argv.size == 1 && ModuleReplay::TARGET.match?(argv.first)
    raise ArgumentError, "choose one replay mode" if [all, !roots.empty?, !only_file.nil?, !shard.nil?].count(true) != 1
    raise ArgumentError, "expected positive --steps" unless steps.positive?
    raise ArgumentError, "--from-export requires explicit --steps=N" unless steps_supplied
    if stack_interval && (!stack_interval.finite? || stack_interval < 0.1 || stack_interval > 3600)
      raise ArgumentError, "profile stack interval must be between 0.1 and 3600 seconds"
    end
    if slow_only && (!slow_only.finite? || slow_only.negative?)
      raise ArgumentError, "slow-only threshold must be a finite nonnegative number"
    end
    raise ArgumentError, "max-rss-mib must be positive" if max_rss_mib && !max_rss_mib.positive?
    if !memory_interval.finite? || memory_interval < 0.1 || memory_interval > 3600
      raise ArgumentError, "profile memory interval must be between 0.1 and 3600 seconds"
    end

    target = argv.first
    roots = ModuleReplay.read_only_roots(only_file) if only_file
    raise ArgumentError, "duplicate selected roots" unless roots.uniq.size == roots.size
    rows = ModuleReplay.read_existing_export(source, target: target)
    entries = ModuleReplay.merge_modules(rows)
    if shard
      index, count = shard
      roots = ModuleReplay.root_shard(entries.map { |entry| entry.fetch("name") }, index, count)
      raise ArgumentError, "root shard is empty" if roots.empty?
    elsif all
      roots = entries.map { |entry| entry.fetch("name") }
    end
    unknown = roots - entries.map { |entry| entry.fetch("name") }
    raise ArgumentError, "unknown declarations: #{unknown.join(', ')}" unless unknown.empty?

    replay = InstrumentedReplay.new(entries, **rows.environment_options.merge(steps: steps),
                                    stack_interval: stack_interval, slow_only: slow_only,
                                    max_rss_mib: max_rss_mib, memory_interval: memory_interval)
    begin
      results = replay.run(roots: roots, compare_metadata: true)
    rescue RssLimitExceeded, RssLimitUnavailable => error
      details = if error.is_a?(RssLimitExceeded)
                  { reason: "max-rss-exceeded", currentRssBytes: error.current_rss_bytes,
                    peakRssBytes: error.peak_rss_bytes, limitRssBytes: error.limit_bytes }
                else
                  { reason: "rss-unavailable", error: error.message }
                end
      puts JSON.generate({ profileOnly: true, status: "incomplete", **details,
                           declarationsCompleted: replay.completed_count })
      return 75
    end
    if all
      expected = entries.map { |entry| entry.fetch("name") }.sort
      unless results.keys.sort == expected
        missing = expected - results.keys
        unexpected = results.keys - expected
        abort "incomplete replay names: missing #{missing.first(10).join(', ')}; unexpected #{unexpected.first(10).join(', ')}"
      end
    end
    ModuleReplay.validate_replay_results!(results, entries, allow_failures: true)
    invalid = results.select { |_, (status, _)| !%w[checked assumed generated primitive].include?(status) }
    unless invalid.empty?
      details = invalid.first(10).map { |name, (status, why)| "#{name}: #{status} #{why}" }.join("; ")
      abort "incomplete replay outcomes: #{details}"
    end
    validate_full_run!(replay, rows, entries, results, target) if all
    puts JSON.generate({ profileOnly: true, target: target, declarations: results.size,
                         counts: results.values.map(&:first).tally.sort.to_h })
    0
  end

  def validate_full_run!(replay, rows, entries, results, target)
    axioms = results.select { |_, result| result.first == "assumed" }.keys.sort
    expected_axioms = %w[Classical.choice Quot.lcInv Quot.sound isScalarObj lcAny lcCast
                         lcErased lcProof lcUnreachable lcVoid sorryAx]
    expected_axioms << "propext" if rows.any? { |source, _| source == "Init.Core" }
    raise "unexpected axioms" unless axioms == expected_axioms.sort

    entries.each do |entry|
      name = entry.fetch("name")
      raise "missing module for #{name}" unless replay.checker.module_index_for(name) == entry.fetch("origin")
    end
    replay.verify_exports
    rows.extras.each do |_, name, expected_index, declared|
      raise "wrong auxiliary origin: #{name}" unless replay.checker.module_index_for(name) == expected_index
      next if declared

      begin
        replay.checker.constant_info(name)
        raise "unexpected declaration: #{name}"
      rescue MiniLean::Error => error
        raise unless error.kind == :unknownConstant
      end
    end
    expected_extras = { "Init.Prelude" => 411, "Init.Core" => 4347 }[target]
    raise "incomplete auxiliary names" if expected_extras && rows.extra_origins.size != expected_extras
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  begin
    exit ReplayProfile.run(ARGV)
  rescue OptionParser::ParseError, ArgumentError, RuntimeError, SystemCallError, KeyError => error
    warn "REPLAY PROFILE FAILED: #{error.message}"
    exit 1
  end
end
