# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require_relative "../lib/trace"
require_relative "../tools/trace_parity_probe"

class TraceTest < Minitest::Test
  def setup
    TraceParityProbe.register_classes
  end

  def test_registered_boolean_options_match_lean
    assert_equal [
      "TRACEPARITY default false", "TRACEPARITY root-on true", "TRACEPARITY root-off false",
      "TRACEPARITY child-inherited true", "TRACEPARITY child-overridden-off false",
      "TRACEPARITY child-direct-on true", "TRACEPARITY child-wrong-kind-inherits true",
      "TRACEPARITY root-wrong-kind false", "TRACEPARITY unregistered-child false",
      "TRACEPARITY deep-inherited true", "TRACEPARITY deep-parent-off false",
      "TRACEPARITY trace-unrelated false", "TRACEPARITY literal-trace-name true",
      "TRACEPARITY unregistered-option-on true", "TRACEPARITY unregistered-option-off false",
      "TRACEPARITY before-exception false",
      "TRACEPARITY inside-exception true", "TRACEPARITY exception-options-restored true",
      "TRACEPARITY after-exception false"
    ], TraceParityProbe.ruby_rows
  end

  def test_message_formatting_is_deferred_until_the_class_is_enabled
    count = 0
    output = StringIO.new
    refute MiniLean::Trace.emit("rubyKernelProbe", io: output) { |stream| count += 1; stream << "off" }
    assert_equal 0, count
    assert_equal "", output.string

    MiniLean::Trace.with_options("trace.rubyKernelProbe" => true) do
      emitted = MiniLean::Trace.emit("rubyKernelProbe", io: output) do |stream|
        count += 1
        stream << "first" << " second\n"
      end
      assert emitted
    end
    assert_equal 1, count
    assert_equal "[rubyKernelProbe] first second\n", output.string

    stderr = StringIO.new
    previous_stderr = $stderr
    begin
      $stderr = stderr
      MiniLean::Trace.with_options("trace.rubyKernelProbe" => true) do
        MiniLean::Trace.emit("rubyKernelProbe") { |stream| stream << "stderr\n" }
      end
    ensure
      $stderr = previous_stderr
    end
    assert_equal "[rubyKernelProbe] stderr\n", stderr.string
  end

  def test_partial_message_is_flushed_with_prefix_when_formatter_raises
    output = StringIO.new
    error = assert_raises(RuntimeError) do
      MiniLean::Trace.with_options("trace.rubyKernelProbe" => true) do
        MiniLean::Trace.emit("rubyKernelProbe", io: output) do |stream|
          stream << "before exception"
          raise "formatter failed"
        end
      end
    end
    assert_equal "formatter failed", error.message
    assert_equal "[rubyKernelProbe] before exception", output.string
  end

  def test_scoped_options_are_thread_local_and_restore_after_exceptions
    MiniLean::Trace.with_options("trace.rubyKernelProbe" => true) do
      results = 2.times.map do |index|
        Thread.new do
          own = { "trace.rubyKernelProbe" => index == 0 }
          MiniLean::Trace.with_options(own) do
            before = MiniLean::Trace.enabled?("rubyKernelProbe")
            begin
              MiniLean::Trace.with_options("trace.rubyKernelProbe" => !before) { raise "scope" }
            rescue RuntimeError
              nil
            end
            [before, MiniLean::Trace.enabled?("rubyKernelProbe"), MiniLean::Trace.current_options]
          end
        end
      end.map(&:value)
      assert_equal [true, true, { "trace.rubyKernelProbe" => true }], results[0]
      assert_equal [false, false, { "trace.rubyKernelProbe" => false }], results[1]
      assert MiniLean::Trace.enabled?("rubyKernelProbe")
    end
    refute MiniLean::Trace.enabled?("rubyKernelProbe")
  end
end
