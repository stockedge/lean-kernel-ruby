# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module ResourceMemoryProbe
  module_function

  MEMORY_LIMIT_BYTES = 1024 * 1024

  def ruby_rows
    [
      "MEMCHECK under #{decl_status("MemoryUnder", 2)}",
      "MEMCHECK over #{decl_status("MemoryOver", 300)}"
    ]
  end

  def decl_status(name, depth)
    type = depth.times.reduce(["sort", 0]) do |term, _|
      ["mdata", {}, term]
    end
    MiniLean::Checker.new.add_decl_core(:axiom, name: name, type: type, max_memory: MEMORY_LIMIT_BYTES,
                                        memory_usage: -> { MiniLean::ProcessMemory.sample })
    "ok"
  rescue MiniLean::ExcessiveMemory
    "memory"
  end

  def compare
    executable = File.expand_path("../tmp/resource_memory_native.exe", __dir__)
    abort "build tools/ResourceMemory.lean with tools/build_resource_memory_native.ps1 first" unless File.file?(executable)
    output, status = Open3.capture2e(executable)
    abort output unless status.success?
    official = output.lines.grep(/^MEMCHECK /).map(&:strip)
    actual = ruby_rows
    abort "Lean #{official.inspect}; Ruby #{actual.inspect}" unless official == actual
    puts actual
  end
end

ResourceMemoryProbe.compare if $PROGRAM_NAME == __FILE__
