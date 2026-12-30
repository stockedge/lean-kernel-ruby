# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module CheckSystemPlacementProbe
  module_function

  def native_rows
    exe = File.expand_path("../tmp/heartbeat_accounting_native.exe", __dir__)
    raise "run tools/build_heartbeat_accounting_native.ps1 first" unless File.file?(exe)

    output, status = Open3.capture2e(exe)
    raise "native check_system probe failed: #{output}" unless status.success?
    output.lines.filter_map do |line|
      match = line.match(/^SYS_NATIVE (\S+) (\d+) (\d+)$/)
      [match[1], [native_status(match[2].to_i), match[3].to_i]] if match
    end.to_h
  end

  def native_status(code)
    { 0 => :ok, 1 => :error, 2 => :timeout, 3 => :interrupted, 4 => :depth }.fetch(code)
  end

  def attempt(checker, counter, term, cancelled: nil, limit: 1)
    before = counter.total
    status = begin
      checker.with_limits(max_heartbeats: limit, counter: counter, cancelled: cancelled) do
        checker.kernel_infer_type(term)
      end
      :ok
    rescue MiniLean::HeartbeatExceeded
      :timeout
    rescue MiniLean::Interrupted
      :interrupted
    rescue MiniLean::Error
      :error
    end
    [status, (counter.total - before) & MiniLean::Budget::USIZE_MAX]
  end

  def ruby_rows
    Thread.new do
      checker = MiniLean::Prelude.new
      loose = ["var", 0]
      valid = ["const", "Nat", []]
      cancelled = -> { true }
      rows = {}
      rows["loose"] = attempt(checker, MiniLean::Budget::Counter.new(0), loose)
      rows["loose-cancelled"] = attempt(checker, MiniLean::Budget::Counter.new(0), loose, cancelled: cancelled)
      rows["valid-cancelled"] = attempt(checker, MiniLean::Budget::Counter.new(0), valid, cancelled: cancelled)
      rows["valid-heartbeat"] = attempt(checker, MiniLean::Budget::Counter.new(0), valid)
      rows["valid-sort"] = attempt(checker, MiniLean::Budget::Counter.new(0), ["sort", 0])

      cumulative = MiniLean::Budget::Counter.new(0)
      rows["cumulative-first"] = attempt(checker, cumulative, valid)
      rows["cumulative-second"] = attempt(checker, cumulative, ["const", "Bool", []])

      cancel_at_limit = MiniLean::Budget::Counter.new(0)
      first = attempt(checker, cancel_at_limit, valid)
      raise "cancel-at-limit precondition failed: #{first}" unless first == [:ok, 1]
      rows["cancel-at-limit"] = attempt(checker, cancel_at_limit, valid, cancelled: cancelled)
      rows
    end.value
  end

  def compare
    official = native_rows
    ruby = ruby_rows
    expected_labels = %w[loose loose-cancelled valid-cancelled valid-heartbeat valid-sort cumulative-first cumulative-second cancel-at-limit]
    raise "official labels mismatch: #{official.keys}" unless official.keys == expected_labels
    raise "Ruby labels mismatch: #{ruby.keys}" unless ruby.keys == expected_labels
    official_statuses = {
      "loose" => :error,
      "loose-cancelled" => :error,
      "valid-cancelled" => :interrupted,
      "valid-heartbeat" => :ok,
      "valid-sort" => :ok,
      "cumulative-first" => :ok,
      "cumulative-second" => :timeout,
      "cancel-at-limit" => :interrupted
    }
    raise "official status mismatch: #{official}" unless official.transform_values(&:first) == official_statuses
    ruby_expected = {
      "loose" => [:error, 0],
      "loose-cancelled" => [:error, 0],
      "valid-cancelled" => [:interrupted, 0],
      "valid-heartbeat" => [:ok, 1],
      "valid-sort" => [:ok, 1],
      "cumulative-first" => [:ok, 1],
      "cumulative-second" => [:timeout, 1],
      "cancel-at-limit" => [:interrupted, 0]
    }
    raise "Ruby check_system transitions mismatch: #{ruby}" unless ruby == ruby_expected
    official.each do |label, (status, delta)|
      ruby_status, check_delta = ruby.fetch(label)
      raise "status mismatch for #{label}: Lean=#{status}, Ruby=#{ruby_status}" unless status == ruby_status
    end
    official.each do |label, (status, delta)|
      puts "SYS_NATIVE #{label} #{status} official_alloc_delta=#{delta} ruby_check_delta=#{ruby.fetch(label).last}"
    end
  end
end

CheckSystemPlacementProbe.compare if $PROGRAM_NAME == __FILE__
