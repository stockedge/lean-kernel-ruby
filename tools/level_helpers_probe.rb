# frozen_string_literal: true

require "open3"
require "json"
require_relative "../lib/levels"

module LevelHelpersProbe
  module_function

  LEVEL_CASES = {
    "zero" => 0,
    "explicit-two" => [:succ, [:succ, 0]],
    "succ-param" => [:succ, :u],
    "max-zero" => [:max, 0, 0],
    "imax-zero-right" => [:imax, :u, 0],
    "imax-zero-left" => [:imax, 0, :u],
    "succ-max" => [:succ, [:max, :u, :v]],
    "mvar" => [:mvar, "hole"]
  }.freeze

  UNDEF_CASES = {
    "left-first" => [[:max, :u, :v], []],
    "skip-left" => [[:max, :u, :v], [:u]],
    "all-allowed" => [[:max, :u, :v], %i[u v]],
    "duplicate-allowed" => [[:max, :u, :v], %i[u u]],
    "duplicate-occurrence" => [[:max, :u, :u], []],
    "imax-dropped-left" => [[:imax, :u, 0], []],
    "only-mvar" => [[:mvar, "hole"], []],
    "nested-order" => [[:imax, [:max, :v, :u], :w], [:v]]
  }.freeze

  LT_CASES = {
    "parameter-name" => [:u, :v],
    "parameter-name-reverse" => [:v, :u],
    "successor-child" => [[:succ, :u], [:succ, :v]],
    "max-children" => [[:max, :u, :v], [:max, :u, :w]],
    "constructor-kind" => [[:max, :u, :v], [:imax, :u, :v]],
    "equal-shape" => [[:max, :u, :v], [:max, :u, :v]],
    "nested-succ-param" => [[:max, [:succ, :u], :v], [:max, :v, [:succ, :u]]],
    "depth-first" => [[:succ, :u], [:max, :u, :v]],
    "explicit-depth" => [[:succ, [:succ, 0]], [:succ, 0]]
  }.freeze

  MISC_CASES = {
    "misc-zero" => 0, "misc-one" => 1, "misc-param" => :u,
    "misc-mvar" => [:mvar, "hole"], "misc-max" => [:max, 0, [:succ, :u]],
    "misc-imax" => [:imax, :u, 0]
  }.freeze

  GEQ_CASES = {
    "contains-param" => [[:max, :u, :v], :u],
    "succ-offset" => [[:succ, :u], :u],
    "zero-bottom" => [[:max, :u, :v], 0],
    "reverse-false" => [:u, [:max, :u, :v]],
    "imax-split" => [[:imax, :u, :v], :v]
  }.freeze

  def flags(level)
    (MiniLean::Levels.is_explicit?(level) ? 1 : 0) |
      (MiniLean::Levels.normalizes_to_zero?(level) ? 2 : 0)
  end

  def offset_text(level)
    base, amount = MiniLean::Levels.offset(level)
    "#{JSON.generate(encode_level(base))} #{amount}"
  end

  def encode_level(level)
    case level
    when Integer then level
    when Symbol then ["param", level.to_s]
    when MiniLean::Levels::Parameter then ["param", level.name.to_s]
    when Array
      case level
      in [:mvar, id] then ["mvar", id.to_s]
      in [:succ, child] then ["succ", encode_level(child)]
      in [:max | :imax, left, right] then [level.first.to_s, encode_level(left), encode_level(right)]
      else raise MiniLean::Error, "invalid universe #{level.inspect}"
      end
    else raise MiniLean::Error, "invalid universe #{level.inspect}"
    end
  end

  def lt_flags(left, right)
    (MiniLean::Levels.is_lt?(left, right, use_hash: true) ? 1 : 0) |
      (MiniLean::Levels.is_lt?(left, right, use_hash: false) ? 2 : 0) |
      (MiniLean::Levels.is_lt?(right, left, use_hash: true) ? 4 : 0) |
      (MiniLean::Levels.is_lt?(right, left, use_hash: false) ? 8 : 0)
  end

  def ruby_rows
    level_rows = LEVEL_CASES.map do |label, level|
      ["LEVELHELP #{label}", "#{flags(level)} #{offset_text(level)}"]
    end
    undef_rows = UNDEF_CASES.map do |label, (level, allowed)|
      result = MiniLean::Levels.get_undef_param(level, allowed)&.to_s || "-"
      ["LEVELUNDEF #{label}", result]
    end
    lt_rows = LT_CASES.map do |label, (left, right)|
      ["LEVELLT #{label}", lt_flags(left, right).to_s]
    end
    misc_rows = MISC_CASES.map do |label, level|
      flags = (MiniLean::Levels.is_one?(level) ? 1 : 0) |
        (MiniLean::Levels.has_param?(level) ? 2 : 0) |
        (MiniLean::Levels.has_mvar?(level) ? 4 : 0) |
        (MiniLean::Levels.is_not_zero?(level) ? 8 : 0)
      ["LEVELMISC #{label}", flags.to_s]
    end
    geq_rows = GEQ_CASES.map do |label, (left, right)|
      bits = (MiniLean::Levels.is_geq?(left, right) ? 1 : 0) |
        (MiniLean::Levels.is_geq_core?(MiniLean::Levels.normal(left), MiniLean::Levels.normal(right)) ? 2 : 0)
      ["LEVELGEQ #{label}", bits.to_s]
    end
    updates = {
      "succ" => MiniLean::Levels.update_succ([:succ, :u], :v),
      "max-simplifies" => MiniLean::Levels.update_max([:max, :u, :v], 0, :v),
      "imax-simplifies" => MiniLean::Levels.update_max([:imax, :u, :v], :u, [:succ, :v]),
      "replace-param" => MiniLean::Levels.replace_level_with([:max, :u, [:succ, :u]]) do |part|
        part == :u ? [:succ, :v] : nil
      end
    }
    update_rows = updates.map do |label, level|
      ["LEVELUPDATE #{label}", JSON.generate(encode_level(level))]
    end
    params = MiniLean::Levels.lparams_to_levels(%i[u v])
    lparams_rows = [["LEVELLPARAMS", JSON.generate(params.map { |name| encode_level(name) })]]
    visit_tree = [:max, [:max, :u, :v], [:succ, :w]]
    visit_levels = lambda do |prune|
      seen = []
      MiniLean::Levels.for_each_level(visit_tree) do |part|
        seen << part
        !(prune && part.equal?(visit_tree[1]))
      end
      seen
    end
    visits = { "full" => visit_levels.call(false), "pruned" => visit_levels.call(true) }
    visit_rows = visits.map do |label, levels|
      ["LEVELVISIT #{label}", JSON.generate(levels.map { |level| encode_level(level) })]
    end
    (level_rows + undef_rows + lt_rows + misc_rows + geq_rows + update_rows + lparams_rows + visit_rows).to_h
  end

  def compare!(binary: ENV.fetch("LEAN_LEVEL_HELPERS_NATIVE", File.expand_path("../tmp/level_helpers_native.exe", __dir__)))
    raise "native level helper probe missing; build with tools/build_level_helpers_native.ps1" unless File.file?(binary)

    output, status = Open3.capture2e(binary)
    raise "native level helper probe failed (#{status.exitstatus}): #{output}" unless status.success?
    native = output.lines.filter_map do |line|
      match = line.match(/\A(LEVELHELP|LEVELUNDEF|LEVELLT|LEVELMISC|LEVELGEQ|LEVELUPDATE|LEVELVISIT) (\S+) (.*)\r?\n?\z/)
      ["#{match[1]} #{match[2]}", match[3].strip] if match
    end.to_h
    if match = output.match(/^LEVELLPARAMS (.*)$/)
      native["LEVELLPARAMS"] = match[1].strip
    end
    ruby = ruby_rows
    raise "native helper labels differ: Lean=#{native.keys.sort}, Ruby=#{ruby.keys.sort}" unless native.keys.sort == ruby.keys.sort
    native.each do |label, actual|
      expected = ruby.fetch(label)
      raise "#{label} mismatch: Lean=#{actual.inspect}, Ruby=#{expected.inspect}" unless actual == expected
    end
    puts "LEVELHELPERS C++/Ruby matched: #{native.length} direct rows"
    true
  end
end

LevelHelpersProbe.compare! if $PROGRAM_NAME == __FILE__
