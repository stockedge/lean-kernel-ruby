# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"
require_relative "environment_add_probe"

module ConstantInfoAddProbe
  module_function

  KINDS = %i[axiom definition theorem opaque quotient inductive constructor recursor].freeze

  def executable
    File.expand_path("../tmp/declaration_add_native.exe", __dir__)
  end

  def native_ready?
    return false unless File.file?(executable)

    sources = %w[declaration_add_native.cpp DeclarationAddNative.lean].map do |name|
      File.join(__dir__, name)
    end
    sources.all? { |source| File.mtime(executable) >= File.mtime(source) }
  end

  def native_rows
    raise "run tools/build_declaration_add_native.ps1 first" unless native_ready?

    output, status = Open3.capture2e({ "MINILEAN_INFO_ONLY" => "1" }, executable)
    raise "native ConstantInfo add probe failed (#{status.exitstatus}): #{output}" unless status.success?

    rows = output.lines.filter_map do |line|
      match = line.match(/^INFOADD (\S+) ([01])$/)
      [match[1], match[2].to_i == 1] if match
    end
    expected = KINDS.length
    raise "native ConstantInfo add probe returned #{rows.length} rows; expected #{expected}" unless rows.length == expected
    raise "native ConstantInfo add probe returned duplicate labels" unless rows.map(&:first).uniq.length == rows.length

    rows.to_h
  end

  def ruby_rows
    env = MiniLean::Prelude.new
    rows = KINDS.to_h do |kind|
      name = "NativeInfo.#{kind}"
      info = EnvironmentAddProbe.info(kind, name)
      inserted = env.add_constant_info(info)
      [kind.to_s, inserted.find_constant(name) == info]
    end

    rows
  end

  def malformed_rows
    env = MiniLean::Prelude.new
    malformed_axiom = MiniLean::Environment::ConstantInfo.new(
      name: "NativeInfo.badAxiomType", kind: :axiom, levels: [],
      type: ["const", "Nat.zero", []], value: nil, safety: :safe, details: {}
    )
    malformed_definition = MiniLean::Environment::ConstantInfo.new(
      name: "NativeInfo.badDefinitionType", kind: :definition, levels: [],
      type: ["const", "Nat", []], value: ["sort", 0], safety: :safe,
      details: { hint: 0, all: ["NativeInfo.badDefinitionType"] }
    )
    [
      ["malformed-axiom-type", malformed_axiom],
      ["malformed-definition-type", malformed_definition]
    ].to_h do |label, info|
      inserted = env.add_constant_info(info)
      [label, inserted.find_constant(info.name) == info]
    end
  end

  def compare
    native = native_rows
    ruby = ruby_rows
    raise "ConstantInfo add probe labels differ: Lean=#{native.keys} Ruby=#{ruby.keys}" unless native.keys.sort == ruby.keys.sort

    native.each do |label, observed|
      expected = ruby.fetch(label)
      raise "ConstantInfo add mismatch for #{label}: Lean=#{observed}, Ruby=#{expected}" unless observed == expected
      raise "Lean rejected direct ConstantInfo add for #{label}" unless observed
    end
    malformed = malformed_rows
    raise "Ruby direct add rejected malformed info: #{malformed.inspect}" unless malformed.values.all?
    puts "Lean environment::add(constant_info) と Ruby が #{native.length} 件で一致。Ruby の未検査型入力 #{malformed.length} 件も保存を確認"
  end
end

ConstantInfoAddProbe.compare if $PROGRAM_NAME == __FILE__
