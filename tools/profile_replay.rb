# frozen_string_literal: true

require "json"
require "optparse"
require_relative "module_replay"

module ReplayProfile
  class InstrumentedReplay < ModuleReplay
    MAX_BACKTRACE_FRAMES = 24
    MAX_ACTIVE_NAMES = 16

    def initialize(entries, profile_io: $stderr, stack_interval: nil, **options)
      super(entries, **options)
      @profile_io = profile_io
      @stack_interval = stack_interval
      @profile_mutex = Mutex.new
      @active_names = []
      @profile_watcher = nil
    end

    def run(**options, &block)
      start_stack_watcher if @stack_interval
      super
    ensure
      stop_stack_watcher
    end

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
      @profile_mutex.synchronize do
        @active_names << name
        @active_names.shift while @active_names.length > MAX_ACTIVE_NAMES
        emit_locked("start", kind: kind, name: name)
      end
      result = yield
      result
    rescue Exception => error
      raised = error
      raise
    ensure
      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started if started
      gc_after = gc_snapshot if started
      @profile_mutex.synchronize do
        index = @active_names.rindex(name)
        @active_names.delete_at(index) if index
        if started
          emit_locked("finish", kind: kind, name: name, elapsedSeconds: elapsed,
                      gcCount: gc_after.fetch(:count) - gc_before.fetch(:count),
                      allocatedObjects: gc_after.fetch(:allocated) - gc_before.fetch(:allocated),
                      liveSlotsDelta: gc_after.fetch(:live) - gc_before.fetch(:live),
                      status: result&.first || ("raised" if raised),
                      errorClass: raised&.class&.name, errorMessage: raised&.message&.slice(0, 300))
        end
      end
    end

    def gc_snapshot
      stats = GC.stat
      { count: stats.fetch(:count), allocated: stats.fetch(:total_allocated_objects),
        live: stats.fetch(:heap_live_slots) }
    end

    def emit_locked(event, **fields)
      @profile_io.puts(JSON.generate({ event: event, monotonicSeconds: Process.clock_gettime(Process::CLOCK_MONOTONIC),
                                       active: @active_names.last, activeStack: @active_names.last(MAX_ACTIVE_NAMES),
                                       **fields }))
      @profile_io.flush
    end

    def start_stack_watcher
      interval = @stack_interval
      main = Thread.main
      @profile_watcher = Thread.new do
        loop do
          sleep interval
          names = @profile_mutex.synchronize { @active_names.dup }
          next if names.empty?

          frames = main.backtrace || []
          @profile_mutex.synchronize do
            emit_locked("threadBacktrace", active: names.last,
                        activeStack: names.last(MAX_ACTIVE_NAMES),
                        frames: frames.first(MAX_BACKTRACE_FRAMES))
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
                                    stack_interval: stack_interval)
    results = replay.run(roots: roots, compare_metadata: true)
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
