# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module EnvironmentHeaderProbe
  module_function

  def run!
    lean_file = File.expand_path("environment_header_probe.lean", __dir__)
    output, error, status = Open3.capture3("lake", "env", "lean", lean_file,
                                           chdir: File.expand_path("..", __dir__))
    raise "Lean header probe failed:\n#{error}#{output}" unless status.success?

    main = nil
    empty_main = nil
    expected_count = nil
    modules = []
    indexed_modules = []
    changed = original = missing = nil
    output.each_line do |line|
      case line
      when /\AEHEAD main=(.*)\r?\n?\z/
        main = Regexp.last_match(1)
      when /\AEHEAD count=(\d+)\r?\n?\z/
        expected_count = Regexp.last_match(1).to_i
      when /\AEHEAD empty=(.*)\r?\n?\z/
        empty_main = Regexp.last_match(1)
      when /\AEHEAD idx (.*) some \((\d+)\)\r?\n?\z/
        name, index = Regexp.last_match(1), Regexp.last_match(2).to_i
        modules << name
        indexed_modules << [name, index]
      when /\AEHEAD set changed=(\S+) original=(\S+) missing=(none|some \(\d+\))/
        changed, original, missing = Regexp.last_match.captures
      end
    end
    raise "malformed Lean header output" unless main && empty_main && expected_count && changed && original && missing
    raise "Lean emitted #{modules.size} module rows; header declares #{expected_count}" unless modules.size == expected_count
    unless indexed_modules.map(&:last) == (0...expected_count).to_a
      raise "Lean module-index rows are incomplete or out of order"
    end
    raise "Lean missing-module control unexpectedly resolved" unless missing == "none"
    ruby_empty_main = MiniLean::Checker.new.main_module
    raise "empty mainModule differs: Lean=#{empty_main}, Ruby=#{ruby_empty_main}" unless empty_main == ruby_empty_main

    env = MiniLean::Checker.new(module_names: modules, main_module: main)
    raise "mainModule mismatch" unless env.main_module == main && original == env.main_module
    indexed_modules.each do |name, index|
      actual = env.module_index_for_module(name)
      raise "getModuleIdx? mismatch for #{name}: Lean=#{index}, Ruby=#{actual}" unless actual == index
    end
    raise "unknown module should have no index" unless env.module_index_for_module("DefinitelyMissingModule").nil?

    changed_env = env.set_main_module("RubyKernelHeaderProbe")
    raise "setMainModule did not return an independent environment" if changed_env.equal?(env)
    raise "setMainModule changed the parent environment" unless env.main_module == original
    raise "setMainModule mismatch: Lean=#{changed}, Ruby=#{changed_env.main_module}" unless changed_env.main_module == changed
    raise "setMainModule changed module indices" unless changed_env.module_names == env.module_names

    puts "EHEAD-COMPARE OK: mainModule/setMainModule and getModuleIdx? for all #{expected_count} official imported modules; empty=#{empty_main}"
  end
end

EnvironmentHeaderProbe.run! if $PROGRAM_NAME == __FILE__
