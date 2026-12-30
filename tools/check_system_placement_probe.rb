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

  def ruby_defeq_rows
    checker = MiniLean::Prelude.new
    sort = ["sort", 0]
    alpha_left = ["lam", sort, ["var", 0], "x", "default"]
    alpha_right = ["lam", sort, ["var", 0], "y", "default"]
    nested_left = ["lam", sort, ["lam", sort, ["var", 0], "z", "default"], "x", "default"]
    nested_right = ["lam", sort, ["lam", sort, ["var", 0], "w", "default"], "y", "default"]
    beta_left = ["lam", sort, ["app", ["lam", sort, ["var", 0]], ["var", 0]], "x", "default"]
    domain_left = ["lam", ["pi", sort, sort, "a", "default"], ["var", 0], "x", "default"]
    domain_right = ["lam", ["pi", sort, sort, "b", "default"], ["var", 0], "y", "default"]
    mixed_left = ["lam", sort, ["lam", sort, ["var", 0], "z", "default"], "x", "default"]
    mixed_right = ["lam", sort, ["pi", sort, ["var", 0], "z", "default"], "y", "default"]
    mdata_left = ["mdata", [["probe", { "ofBool" => { "v" => true } }]], sort]
    mdata_right = ["mdata", [["probe", { "ofBool" => { "v" => false } }]], sort]
    subvalue, subvalue_raw, subvalue_projection, subproof_projection, subproof_projection_raw = subtype_terms(checker)
    pairs = {
      "alpha" => [alpha_left, alpha_right],
      "nested-alpha" => [nested_left, nested_right],
      "beta-equivalent" => [beta_left, alpha_right],
      "domain-alpha" => [domain_left, domain_right],
      "mixed-lam-pi" => [mixed_left, mixed_right],
      "mdata" => [mdata_left, mdata_right],
      "dependent-projection-value" => [subvalue_projection, checker.proj("Subtype", 0, subvalue_raw)],
      "dependent-projection-proof" => [subproof_projection, checker.proj("Subtype", 1, subvalue_raw)],
      "metadata-dependent-projection" => [metadata(subproof_projection), checker.proj("Subtype", 1, subvalue_raw)]
    }
    rows = {}
    pairs.each do |label, (left, right)|
      limits = label.start_with?("dependent-projection", "metadata-dependent-projection") ? (1..64) : (1..16)
      limits.each do |limit|
        counter = MiniLean::Budget::Counter.new(0)
        status = begin
          result = checker.with_limits(max_heartbeats: limit, counter: counter) do
            checker.kernel_is_def_eq?(left, right)
          end
          result ? :true : :false
        rescue MiniLean::HeartbeatExceeded
          :timeout
        end
        rows["#{label}-#{limit}"] = status
      end
    end
    rows
  end

  def subtype_terms(checker)
    nat = checker.const("Nat")
    zero = checker.const("Nat.zero")
    predicate = checker.lam(nat, checker.app(checker.const("Eq", 1), nat,
                                             checker.var(0), checker.var(0)))
    proof = checker.app(checker.const("Eq.refl", 1), nat, zero)
    value = checker.app(checker.const("Subtype.mk", 1), nat, predicate, zero, proof)
    raw_value = checker.app(checker.const("Subtype.mk", 1), nat, predicate, checker.nat(0), proof)
    [value, raw_value, checker.proj("Subtype", 0, value), checker.proj("Subtype", 1, value),
     checker.proj("Subtype", 1, raw_value)]
  end

  def metadata(term)
    ["mdata", [["probe", { "ofBool" => { "v" => true } }]], term]
  end

  def ruby_type_rows(operation)
    checker = MiniLean::Prelude.new
    metadata_sort = metadata(checker.sort(0))
    metadata_app = metadata(checker.app(checker.const("Nat.succ"), checker.const("Nat.zero")))
    _value, _raw, value_projection, proof_projection, = subtype_terms(checker)
    cases = {
      "metadata-sort" => metadata_sort,
      "metadata-application" => metadata_app,
      "dependent-value-projection" => value_projection,
      "dependent-proof-projection" => proof_projection,
      "metadata-dependent-projection" => metadata(proof_projection)
    }
    rows = {}
    cases.each do |label, term|
      (1..64).each do |limit|
        counter = MiniLean::Budget::Counter.new(0)
        status = begin
          checker.with_limits(max_heartbeats: limit, counter: counter) do
            operation == :infer ? checker.kernel_infer_type(term) : checker.infer(term)
          end
          :ok
        rescue MiniLean::HeartbeatExceeded
          :timeout
        rescue MiniLean::Interrupted
          :interrupted
        rescue MiniLean::Error
          :error
        end
        rows["#{label}-#{limit}"] = status
      end
    end
    rows
  end

  def ruby_whnf_rows
    checker = MiniLean::Prelude.new
    cancelled = -> { true }
    rows = {}
    { "sort-cancelled" => ["sort", 0], "literal-cancelled" => ["nat", 12],
      "constant-cancelled" => ["const", "Nat", []] }.each do |label, term|
      rows[label] = attempt_whnf(checker, term, cancelled: cancelled, limit: 1)
    end
    rows["constant-limit-1"] = attempt_whnf(checker, ["const", "Nat", []], limit: 1)
    rows
  end

  def ruby_recursor_rows
    checker = MiniLean::Prelude.new
    nat = checker.const("Nat")
    step = checker.lam(nat, checker.lam(nat, checker.app(checker.const("Nat.succ"), checker.var(0))))
    recursor = checker.app(checker.const("Nat.rec", 1), checker.lam(nat, nat),
                           checker.const("Nat.zero"), step)
    terms = {
      "nat-rec-raw" => checker.app(recursor, checker.nat(0)),
      "nat-rec-ctor" => checker.app(recursor, checker.const("Nat.zero"))
    }
    terms.flat_map do |label, term|
      (1..16).map do |limit|
        ["#{label}-#{limit}", attempt_whnf(checker, term, limit: limit).first]
      end
    end.to_h
  end

  def attempt_whnf(checker, term, cancelled: nil, limit: 1)
    counter = MiniLean::Budget::Counter.new(0)
    status = begin
      checker.with_limits(max_heartbeats: limit, counter: counter, cancelled: cancelled) do
        checker.kernel_whnf(term)
      end
      :ok
    rescue MiniLean::HeartbeatExceeded
      :timeout
    rescue MiniLean::Interrupted
      :interrupted
    rescue MiniLean::Error
      :error
    end
    [status, counter.total]
  end

  def native_placement_rows
    exe = File.expand_path("../tmp/heartbeat_accounting_native.exe", __dir__)
    raise "run tools/build_heartbeat_accounting_native.ps1 first" unless File.file?(exe)

    output, status = Open3.capture2e(exe)
    raise "native placement probe failed (#{status.exitstatus}): #{output}" unless status.success?
    defeq = {}
    infer = {}
    check = {}
    whnf = {}
    recursor = {}
    output.lines.each do |line|
      if (match = line.match(/^(DEFEQ|INFER|CHECK|WHNF|REC)_NATIVE (\S+) (\d+)$/))
        kind, label, code = match.captures
        value = code.to_i
        case kind
        when "DEFEQ"
          defeq[label] = { 0 => :true, 1 => :false, 2 => :timeout, 3 => :interrupted, 4 => :depth }.fetch(value)
        when "INFER"
          infer[label] = native_status(value)
        when "CHECK"
          check[label] = native_status(value)
        when "WHNF"
          whnf[label] = native_status(value)
        when "REC"
          recursor[label] = native_status(value)
        end
      end
    end
    [defeq, infer, check, whnf, recursor]
  end

  def compare_kernel_placements
    official_defeq, official_infer, official_check, official_whnf, official_recursor = native_placement_rows
    ruby_defeq = ruby_defeq_rows
    ruby_infer = ruby_type_rows(:infer)
    ruby_check = ruby_type_rows(:check)
    ruby_whnf = ruby_whnf_rows.transform_values(&:first)
    ruby_recursor = ruby_recursor_rows
    [["defeq", official_defeq, ruby_defeq], ["infer", official_infer, ruby_infer],
     ["check", official_check, ruby_check], ["whnf", official_whnf, ruby_whnf],
     ["recursor", official_recursor, ruby_recursor]].each do |label, official, ruby|
      raise "native/Ruby #{label} probe labels differ: #{official.keys} vs #{ruby.keys}" unless official.keys.sort == ruby.keys.sort
      official.each do |case_name, expected|
        observed = ruby.fetch(case_name)
        raise "#{label} status mismatch for #{case_name}: Lean=#{expected}, Ruby=#{observed}" unless observed == expected
        puts "#{label.upcase}_NATIVE #{case_name} #{expected}"
      end
    end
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
    compare_kernel_placements
  end
end

CheckSystemPlacementProbe.compare if $PROGRAM_NAME == __FILE__
