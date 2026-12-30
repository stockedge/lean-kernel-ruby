# frozen_string_literal: true

require "open3"
require_relative "../lib/trace"

module TraceParityProbe
  module_function

  ROOT = "rubyKernelProbe"
  CHILD = "#{ROOT}.child"
  DEEP = "#{ROOT}.deep"
  LEAF = "#{DEEP}.leaf"

  def register_classes
    MiniLean::Trace.register_class(ROOT)
    MiniLean::Trace.register_class(CHILD, inherited: true)
    MiniLean::Trace.register_class(DEEP, inherited: true)
    MiniLean::Trace.register_class(LEAF, inherited: true)
    MiniLean::Trace.register_class("trace.x")
  end

  def row(label, class_name, options)
    "TRACEPARITY #{label} #{MiniLean::Trace.enabled?(class_name, options: options)}"
  end

  def ruby_rows
    register_classes
    empty = {}
    parent_on = { "trace.#{ROOT}" => true }
    parent_off = { "trace.#{ROOT}" => false }
    child_off = parent_on.merge("trace.#{CHILD}" => false)
    child_on = { "trace.#{CHILD}" => true }
    child_wrong_kind = parent_on.merge("trace.#{CHILD}" => "not a Bool")
    root_wrong_kind = { "trace.#{ROOT}" => "not a Bool" }
    deep_off = parent_on.merge("trace.#{DEEP}" => false)
    rows = [
      row("default", ROOT, empty), row("root-on", ROOT, parent_on),
      row("root-off", ROOT, parent_off), row("child-inherited", CHILD, parent_on),
      row("child-overridden-off", CHILD, child_off), row("child-direct-on", CHILD, child_on),
      row("child-wrong-kind-inherits", CHILD, child_wrong_kind), row("root-wrong-kind", ROOT, root_wrong_kind),
      row("unregistered-child", "#{ROOT}.other", parent_on), row("deep-inherited", LEAF, parent_on),
      row("deep-parent-off", LEAF, deep_off), row("trace-unrelated", ROOT, { "trace.other" => true }),
      row("literal-trace-name", "trace.x", { "trace.trace.x" => true }),
      row("unregistered-option-on", "#{ROOT}.unregistered", { "trace.#{ROOT}.unregistered" => true }),
      row("unregistered-option-off", "#{ROOT}.unregistered", { "trace.#{ROOT}.unregistered" => false })
    ]
    before = MiniLean::Trace.current_options
    rows << row("before-exception", ROOT, before)
    inside = false
    begin
      MiniLean::Trace.with_options(parent_on) do
        inside = MiniLean::Trace.enabled?(ROOT)
        raise "trace scope restoration probe"
      end
    rescue RuntimeError
      nil
    end
    rows << "TRACEPARITY inside-exception #{inside}"
    restored = MiniLean::Trace.current_options == before
    rows << "TRACEPARITY exception-options-restored #{restored}"
    rows << row("after-exception", ROOT, MiniLean::Trace.current_options)
    rows
  end

  def compare!
    output, status = Open3.capture2e("lean", File.join(__dir__, "TraceParity.lean"))
    raise "official Lean trace probe failed: #{output}" unless status.success?
    official = output.lines.grep(/^TRACEPARITY /).map(&:strip)
    actual = ruby_rows
    raise "trace option mismatch: Lean #{official.inspect}; Ruby #{actual.inspect}" unless official == actual
    puts "公式 Lean checkTraceOption と Ruby が一致: #{actual.length}判定"
    true
  end
end

TraceParityProbe.compare! if $PROGRAM_NAME == __FILE__
