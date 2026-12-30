# frozen_string_literal: true

require "open3"
require "json"
require_relative "../lib/prelude"

module BuiltinTypeProbe
  module_function

  NAMES = %w[Nat Nat.zero Nat.succ Nat.add Eq Eq.refl List List.nil List.cons
             Subtype Subtype.mk Quot Quot.mk Bool Bool.false Bool.true String
             String.ofList Char.ofNat].freeze

  def encode_level(value)
    case value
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
    else term
    end
  end

  def ruby_rows
    checker = MiniLean::Prelude.new
    NAMES.map do |name|
      info = checker.find_constant(name) or raise "missing Ruby builtin #{name}"
      [name, info.levels.map(&:to_s), encode(info.type)]
    end
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "BuiltinTypes.lean"))
    abort output unless status.success?
    official = output.lines.grep(/^BUILTIN /).map do |line|
      JSON.parse(line.delete_prefix("BUILTIN "))
    end
    ruby = ruby_rows
    abort "builtin declaration metadata mismatch:\n" +
          official.zip(ruby).filter_map { |lean, mini| "Lean #{lean.inspect}\nRuby #{mini.inspect}" unless lean == mini }.join("\n") unless official == ruby
    puts "BUILTIN_TYPES #{official.length} exact types matched"
  end
end

BuiltinTypeProbe.compare if $PROGRAM_NAME == __FILE__
