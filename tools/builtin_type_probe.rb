# frozen_string_literal: true

require "open3"
require "json"
require "tmpdir"
require_relative "../lib/prelude"
require_relative "module_replay"

module BuiltinTypeProbe
  module_function

  NAMES = %w[Nat Nat.zero Nat.succ Nat.add Eq Eq.refl List List.nil List.cons
             Subtype Subtype.mk Quot Quot.mk Bool Bool.false Bool.true String
             String.ofList Char.ofNat].freeze

  def encode_level(value)
    case value
    when MiniLean::Levels::Parameter then ["param", value.name.to_s]
    when Symbol then ["param", value.to_s]
    when Integer
      value.times.reduce(0) { |level, _| ["succ", level] }
    when Array
      [value.first.to_s, *value.drop(1).map { |part| encode_level(part) }]
    else value
    end
  end

  def encode(term)
    case term
    in ["sort", level] then ["sort", encode_level(level)]
    in ["const", name, levels] then ["const", name, levels.map { |level| encode_level(level) }]
    in ["app", fn, arg] then ["app", encode(fn), encode(arg)]
    in ["pi" | "lam", domain, body, *rest]
      tag = term[0]
      [tag, encode(domain), encode(body), rest[0] || "_", rest[1] || "default"]
    in ["let", type, value, body, *rest]
      ["let", encode(type), encode(value), encode(body), rest[0] || "_"]
    in ["mdata", metadata, body]
      ["mdata", metadata, encode(body)]
    else term
    end
  end

  def ruby_kind(info)
    info.kind == :quotient ? "quotient" : info.kind.to_s
  end

  def ruby_hint(info)
    return "none" unless info.kind == :definition
    hint = info.details.fetch(:hint)
    hint.is_a?(Integer) ? "regular:#{hint}" : hint.to_s
  end

  def ruby_rows
    checker = MiniLean::Prelude.new
    NAMES.map do |name|
      info = checker.find_constant(name) or raise "missing Ruby builtin #{name}"
      body = info.value && encode(info.value)
      [name, info.levels.map(&:to_s), encode(info.type), ruby_kind(info),
       info.safety == :unsafe, info.safety == :partial, ruby_hint(info), body]
    end
  end

  def cached_export
    path = "tmp/Init.Data.String.Basic/modules.jsonl"
    raise "missing verified ModuleReplay cache" unless File.file?("#{path}.header") && File.file?(path)
    rows = ModuleExport.read(path)
    raise "invalid cached ModuleReplay export" unless rows.is_a?(ModuleExport) && !rows.empty?
    rows
  end

  def exported_environment(directory)
    result = ModuleReplay.export("Init.Data.String.Basic", directory: directory.to_s)
    raise "ModuleReplay.export must return [ModuleExport, output]" unless result.is_a?(Array) && result.length == 2
    rows, output = result
    raise "ModuleReplay.export returned invalid rows" unless rows.is_a?(ModuleExport) && !rows.empty?
    raise "ModuleReplay.export returned invalid output" unless output.is_a?(String) && output.include?("EXPORTED #{rows.size}")
    ModuleReplay.checked_environment(rows, roots: NAMES)
  end

  def exact_environment(use_cache: false)
    return ModuleReplay.checked_environment(cached_export, roots: NAMES) if use_cache

    Dir.mktmpdir("builtin-type-probe-") do |directory|
      exported_environment(directory)
    end
  end

  def replay_rows(use_cache: false)
    checker = exact_environment(use_cache: use_cache)
    NAMES.map do |name|
      info = checker.find_constant(name) or raise "missing replayed builtin #{name}"
      body = info.value && encode(info.value)
      [name, info.levels.map(&:to_s), encode(info.type), ruby_kind(info),
       info.safety == :unsafe, info.safety == :partial, ruby_hint(info), body]
    end
  end

  def compare(use_cache: false)
    output, status = Open3.capture2e("lean", File.join(__dir__, "BuiltinTypes.lean"))
    abort output unless status.success?
    official = output.lines.grep(/^BUILTIN /).map do |line|
      JSON.parse(line.delete_prefix("BUILTIN "))
    end
    raise "official builtin rows must have exactly 8 columns" unless official.all? { |row| row.is_a?(Array) && row.length == 8 }
    raise "official builtin names differ: #{official.map(&:first).inspect}" unless official.map(&:first) == NAMES
    ruby = ruby_rows
    raise "teaching builtin rows must have exactly 8 columns" unless ruby.all? { |row| row.is_a?(Array) && row.length == 8 }
    raise "teaching builtin row names differ" unless ruby.map(&:first) == NAMES
    raise "teaching builtin row count differs" unless ruby.length == official.length
    diffs = official.zip(ruby).filter_map do |lean, mini|
      fields = %w[name levels type kind unsafe partial hint body]
      mismatches = fields.zip(lean, mini).filter_map { |field, a, b| field unless a == b }
      [mini[0], mismatches] unless mismatches.empty?
    end
    known_teaching_body_diffs = %w[Nat.add String.ofList Char.ofNat].map { |name| [name, ["body"]] }
    abort "unexpected teaching Prelude differences: #{diffs.inspect}" unless diffs == known_teaching_body_diffs
    replayed = replay_rows(use_cache: use_cache)
    raise "checked replay rows must have exactly 8 columns" unless replayed.all? { |row| row.is_a?(Array) && row.length == 8 }
    raise "checked replay row count differs" unless replayed.length == official.length
    raise "checked replay row names differ" unless replayed.map(&:first) == NAMES
    replay_diffs = official.zip(replayed).filter_map do |lean, replay|
      fields = %w[name levels type kind unsafe partial hint body]
      mismatches = fields.zip(lean, replay).filter_map { |field, a, b| field unless a == b }
      [replay[0], mismatches] unless mismatches.empty?
    end
    abort "checked replay declaration differences: #{replay_diffs.inspect}" unless replay_diffs.empty?
    puts "BUILTIN_DECLS #{official.length} checked replay declarations matched exactly; teaching bodies remain separate"
  end
end

if $PROGRAM_NAME == __FILE__
  BuiltinTypeProbe.compare(use_cache: ENV["BUILTIN_USE_CACHE"] == "1")
end
