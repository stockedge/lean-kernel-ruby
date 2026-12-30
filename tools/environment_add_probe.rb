# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module EnvironmentAddProbe
  module_function

  def attempt
    yield
    1
  rescue MiniLean::Error
    0
  end

  def info(kind, name)
    details = { marker: "metadata-#{kind}" }
    details.merge!(all: [name], hint: 37) if kind == :definition
    details[:all] = [name] if %i[theorem opaque recursor inductive].include?(kind)
    details.merge!(quot_kind: :type) if kind == :quotient
    details.merge!(inductive: "EnvAdd.Family", index: 3, params: 2, fields: 1) if kind == :constructor
    details.merge!(params: 1, indices: 2, motives: 1, minors: 1, k: true, rules: []) if kind == :recursor
    details.merge!(params: 0, indices: 0, constructors: ["EnvAdd.Ctor"], nested: 0,
                   recursive: false, reflexive: false) if kind == :inductive
    value = ["const", "Nat.zero", []] if %i[definition theorem opaque].include?(kind)
    MiniLean::Environment::ConstantInfo.new(name: name, kind: kind, levels: [:u], type: ["sort", 1],
                                             value: value, safety: :safe, details: details)
  end

  def ruby_rows
    env = MiniLean::Prelude.new
    nat = ["const", "Nat", []]
    cases = [
      ["valid", :axiom, { name: "EnvAdd.Valid", type: nat }],
      ["bad-type", :axiom, { name: "EnvAdd.BadType", type: ["const", "Nat.zero", []] }],
      ["bad-body", :definition, { name: "EnvAdd.BadBody", type: nat,
                                  value: ["const", "True.intro", []] }],
      ["duplicate-levels", :axiom, { name: "EnvAdd.DuplicateLevels", levels: %i[u u],
                                      type: ["sort", :u] }],
      ["collision", :axiom, { name: "Nat", type: ["sort", 1] }]
    ]
    rows = cases.flat_map do |label, kind, fields|
      [
        "ENVADD #{label}-checked #{attempt { env.add_decl_core(kind, **fields) }}",
        "ENVADD #{label}-unchecked #{attempt { env.add_decl_without_checking(kind, **fields) }}"
      ]
    end

    original_nat = env.find_constant("Nat")
    %i[axiom definition theorem opaque quotient inductive constructor recursor].each do |kind|
      name = "EnvAdd.#{kind}"
      stored_info = info(kind, name)
      inserted = env.add_constant_info(stored_info)
      rows << "ENVADD info-#{kind} #{inserted.find_constant(name) == stored_info}"
      duplicate_info = info(kind, "Nat")
      replaced = env.add_constant_info(duplicate_info)
      rows << "ENVADD duplicate-#{kind} #{replaced.find_constant('Nat') == duplicate_info}"
      replacement_info = info(kind, "Nat")
      replacement_info.type = ["sort", 0]
      twice = replaced.add_constant_info(replacement_info)
      rows << "ENVADD replace-#{kind} #{twice.find_constant('Nat') == replacement_info}"
      rows << "ENVADD old-metadata-#{kind} #{twice.find_constant('Nat') != duplicate_info}"
      rows << "ENVADD original-#{kind} #{env.find_constant('Nat') == original_nat}"
    end
    rows
  end

  def compare!
    output, status = Open3.capture2e("lean", "--run", "tools/EnvironmentAdd.lean")
    raise "official Lean environment add probe failed: #{output}" unless status.success?
    native = output.lines.grep(/^ENVADD /).map(&:strip)
    ruby = ruby_rows
    raise "Lean/Ruby environment add mismatch\nLean: #{native.inspect}\nRuby: #{ruby.inspect}" unless native == ruby

    puts "Lean Environment.add / ConstMap.insert と Ruby が #{native.length} 判定で一致"
    true
  end
end

EnvironmentAddProbe.compare! if $PROGRAM_NAME == __FILE__
