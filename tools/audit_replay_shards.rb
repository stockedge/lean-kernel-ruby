# frozen_string_literal: true

require "json"
require "optparse"
require_relative "module_replay"

Dir.chdir(File.expand_path("..", __dir__))
export_path = nil
target = nil
coverage_paths = []
OptionParser.new do |options|
  options.banner = "Usage: ruby tools/audit_replay_shards.rb --from-export=PATH --target=MODULE --coverage=PATH [--coverage=PATH ...]"
  options.on("--from-export=PATH", String) { |path| export_path = path }
  options.on("--target=MODULE", String) { |name| target = name }
  options.on("--coverage=PATH", String) { |path| coverage_paths << path }
end.parse!

abort "--from-export is required" unless export_path
abort "--target is required" unless target
abort "provide at least one --coverage=PATH" if coverage_paths.empty?

begin
  puts JSON.pretty_generate(ModuleReplay.audit_shard_records(coverage_paths, export_path: export_path, target: target))
rescue ArgumentError, JSON::ParserError, RuntimeError, SystemCallError, KeyError => e
  abort "SHARD AUDIT FAILED: #{e.message}"
end
