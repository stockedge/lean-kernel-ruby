# frozen_string_literal: true

require "open3"
require "stringio"
require_relative "../lib/trace"

module TraceNativeProbe
  module_function

  def native_result
    exe = File.expand_path("../tmp/trace_native.exe", __dir__)
    raise "run tools/build_trace_native.ps1 first" unless File.file?(exe)

    stdout, stderr, status = Open3.capture3(exe)
    raise "native trace harness failed (#{status.exitstatus}): #{stdout}\n#{stderr}" unless status.success?
    parsed_rows = stdout.lines.filter_map do |line|
      match = line.match(/^TRACE_NATIVE (\S+) (\d+)$/)
      [match[1], match[2].to_i] if match
    end
    expected_rows = {
      "disabled" => 0,
      "enabled" => 2,
      "disabled-throws" => 0,
      "enabled-throws" => 3,
      "quoted-name" => 2,
      "numeric-name" => 2,
      "structured-inherited" => 2,
      "numeric-does-not-inherit" => 0,
      "nested" => 1
    }
    labels = parsed_rows.map(&:first)
    raise "native trace harness output is incomplete or duplicated: #{stdout}" unless labels.length == expected_rows.length && labels.uniq.length == labels.length
    rows = parsed_rows.to_h
    raise "native deferred trace counts differ: #{rows.inspect}" unless rows == expected_rows
    expected_stderr = "[Trace.demo] visible\n[Trace.demo] partial\n[quoted.class] visible\n[numeric.7] visible\n[quoted.parent.child] inherited\n[Trace.demo] inner\n"
    raise "native trace stderr differs: #{stderr.inspect}" unless stderr == expected_stderr
    [rows, stderr]
  end

  def ruby_result
    cls = "Trace.demo"
    stderr = StringIO.new
    rows = {}
    { "disabled" => [false, "visible\n", false], "enabled" => [true, "visible\n", false],
      "disabled-throws" => [false, "partial\n", true], "enabled-throws" => [true, "partial\n", true] }.each do |label, (enabled, payload, should_raise)|
      deferred = 0
      options = { "trace.#{cls}" => enabled }
      begin
        MiniLean::Trace.with_options(options) do
          MiniLean::Trace.emit(cls, io: stderr) do |output|
            deferred += 1
            output << payload
            raise "probe exception" if should_raise
          end
        end
      rescue RuntimeError
        raise unless should_raise
      end
      raised = should_raise && enabled
      rows[label] = (deferred << 1) | (raised ? 1 : 0)
    end

    names = MiniLean::Names::StructuredName
    { "quoted-name" => names.str(names.anonymous, "quoted.class"),
      "numeric-name" => names.num(names.str(names.anonymous, "numeric"), 7) }.each do |label, class_name|
      MiniLean::Trace.with_options("trace.#{class_name}" => true) do
        MiniLean::Trace.emit(class_name, io: stderr) do |output|
          rows[label] = 2
          output << "visible\n"
        end
      end
    end

    inherited_parent = names.str(names.anonymous, "quoted.parent")
    inherited_child = names.str(inherited_parent, "child")
    MiniLean::Trace.register_class(inherited_child, inherited: true)
    MiniLean::Trace.with_options("trace.#{inherited_parent}" => true) do
      MiniLean::Trace.emit(inherited_child, io: stderr) do |output|
        rows["structured-inherited"] = 2
        output << "inherited\n"
      end
    end
    numeric_child = names.num(inherited_parent, 7)
    MiniLean::Trace.register_class(numeric_child, inherited: true)
    MiniLean::Trace.with_options("trace.#{inherited_parent}" => true) do
      emitted = MiniLean::Trace.emit(numeric_child, io: stderr) { |output| output << "unexpected\n" }
      rows["numeric-does-not-inherit"] = emitted ? 2 : 0
    end

    deferred = 0
    MiniLean::Trace.with_options("trace.#{cls}" => false) do
      MiniLean::Trace.emit(cls, io: stderr) { |output| deferred += 1; output << "outer-before\n" }
      MiniLean::Trace.with_options("trace.#{cls}" => true) do
        MiniLean::Trace.emit(cls, io: stderr) { |output| deferred += 1; output << "inner\n" }
      end
      MiniLean::Trace.emit(cls, io: stderr) { |output| deferred += 1; output << "outer-after\n" }
    end
    rows["nested"] = deferred
    [rows, stderr.string]
  end

  def compare
    native_rows, native_stderr = native_result
    ruby_rows, ruby_stderr = ruby_result
    raise "native/Ruby trace evaluation mismatch: #{native_rows} vs #{ruby_rows}" unless native_rows == ruby_rows
    raise "native/Ruby trace stderr mismatch: #{native_stderr.inspect} vs #{ruby_stderr.inspect}" unless native_stderr == ruby_stderr

    puts "TRACE native/Ruby parity: disabled and deferred, enabled, exception flush, nested option restore"
  end
end

TraceNativeProbe.compare if $PROGRAM_NAME == __FILE__
