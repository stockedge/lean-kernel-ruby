# frozen_string_literal: true

require "open3"
require "json"
require "fileutils"
require_relative "../lib/checker"
require_relative "signature"

module LevelProbe
  module_function

  extend MiniLean::Terms

  def accepts_field?(a, b)
    params = %i[level0 level1 level2]
    family = pi(sort(a), sort(b))
    result = app(const("Box", *params), var(1))
    intro = pi(sort(a), pi(var(0), result))
    MiniLean::Checker.new.inductive({ "Box" => [family, { "Box.mk" => intro }] },
                                    parameters: 1, levels: params)
    true
  rescue MiniLean::Error
    false
  end

  def compare_names(output)
    %w[param mvar].each do |kind|
      rows = output.lines.grep(/^NAMEORDER #{kind} /).map do |line|
        _, _, bits, name = line.chomp.split(" ", 4)
        [name, bits]
      end
      abort "incomplete #{kind} name matrix" unless rows.size == 25 && rows.map(&:first).uniq.size == 25
      keys = rows.to_h { |name, _| [name, MiniLean::Levels.name_order_key(name)] }
      rows.each do |left, expected|
        actual = keys.values.map { |right| (keys.fetch(left) <=> right).negative? ? "1" : "0" }.join
        abort "#{left.inspect}: Lean #{expected}, Ruby #{actual}" unless actual == expected
      end
      puts "NAMEORDER #{kind} #{rows.size**2} ordered pairs"
      check_kernel_order(output, kind, rows.map(&:first))
    end
    expected = output.lines.grep(/^ORDERDECL /).map(&:strip)
    actual = order_declarations
    abort "level declarations: #{actual} vs #{expected}" unless actual == expected
    puts actual
  end

  def check_kernel_order(output, kind, names)
    checker = MiniLean::Checker.new
    expected = output.lines.grep(/^KERNELORDER #{kind} /).map(&:strip)
    levels = names.map { |name| [:succ, kind == "param" ? name.to_sym : [:mvar, name]] }
    actual = names.zip(levels).map do |name, x|
      bits = levels.map do |y|
        checker.kernel_is_def_eq?(sort([:max, x, y]), sort([:imax, x, y])) ? "1" : "0"
      end.join
      "KERNELORDER #{kind} #{bits} #{name}"
    end
    abort "kernel order: #{actual - expected}" unless actual == expected
    puts "KERNELORDER #{kind} #{names.size**2} ordered pairs"
  end

  def order_declarations
    [%i[z a.a], %i[a.a z], %i[z a], %i[a z]].map do |params|
      a, b = params
      x, y = [:succ, a], [:succ, b]
      k = MiniLean::Checker.new
      source = k.polymorphic("Source", params, sort([:max, x, y]))
      result = begin
        k.add_decl_core(:definition, name: "Target", levels: params, type: sort([:imax, x, y]), value: source)
        "ok"
      rescue MiniLean::Error => error
        raise unless error.kind == :declTypeMismatch
        "mismatch"
      end
      "ORDERDECL #{a} #{b} #{result}"
    end
  end

  def compare_collision(output)
    row = output.lines.find { |line| line.start_with?("COLLISION ") }
    abort "missing name collision probe" unless row
    names, left, right, type, same = JSON.parse(row.delete_prefix("COLLISION "))
    checker = MiniLean::Checker.new
    names.each { |name| checker.polymorphic(name, [], sort(1)) }
    abort "name collision" unless !same && checker.kernel_is_def_eq?(left, right) == same
    signature = Signature.new("pair", type, names)
    abort "parameter collision" unless signature.type == sort([:max, :level0, :level1])
    puts "COLLISION distinct constants and parameters"
  end

  def cache_cases
    k = MiniLean::Checker.new
    u = :u
    other = MiniLean::Levels::Parameter.new(:u)
    raw = sort([:max, u, 0])
    k.polymorphic("CachedSort", %i[u v], raw)
    cases = { same: [u, other], nested: [[:succ, u], [:succ, other]],
              distinct: [u, :w], equivalent: [u, [:max, u, 0]] }
    cases.flat_map do |label, (x, y)|
      [[u, other], [other, u]].map do |a, b|
        term = lam(const("CachedSort", a, x), const("CachedSort", b, y))
        result = k.kernel_check(term).fetch(2)
        levels = MiniLean::Levels
        "LEVELCACHE #{label} #{levels.same_tree?(result, raw)} #{levels.same_tree?(result, sort(u))}"
      end
    end
  end

  def merge_cases
    k = MiniLean::Checker.new
    u = MiniLean::Levels::Parameter.new(:u)
    other = MiniLean::Levels::Parameter.new(:u)
    raw = sort([:max, u, 0])
    k.polymorphic("Wrap", [:u], raw)
    %i[max imax].flat_map do |op|
      name = "Merge_#{op}"
      k.polymorphic(name, %i[a b], sort([op, :a, :b]))
      [[u, other], [other, u], [u, u], [other, other]].map do |args|
        chosen = k.kernel_check(const(name, *args)).last
        result = k.kernel_check(const("Wrap", chosen))
        "MERGE #{op} #{result == raw} #{result == sort(u)}"
      end
    end
  end

  def compare_substitution(out)
    checker = MiniLean::Checker.new
    parameter = MiniLean::Levels::Parameter
    u = parameter.new(:u)
    v = parameter.new(:v)
    raw = [:max, u, 0]
    checker.polymorphic("RawLevel", %i[u v], sort([:imax, raw, v]))
    cases = [[u, v], [u, :w], [:w, v], [1, 0], [parameter.new(:u), parameter.new(:v)]]
    rows = cases.map do |a, b|
      type = checker.kernel_check(const("RawLevel", a, b))
      "SUBST #{type == sort([:imax, raw, b])} #{type == sort([:imax, a, b])} #{type == sort(0)}"
    end
    expected = out.lines.grep(/^SUBST /).map(&:strip)
    abort "universe substitution: #{rows} vs #{expected}" unless rows == expected
    puts rows
  end

  def compare_parameter_nodes(out)
    line = out.lines.find { |row| row.start_with?("NODETABLE ") } or abort "missing node table"
    type, nodes, args = JSON.parse(line.delete_prefix("NODETABLE "))
    sig = Signature.new("TwoNodes", type, ["u"], nodes: nodes)
    base = MiniLean::Checker.new.add_decl_core(:axiom, name: sig.name, levels: sig.params, type: sig.type)
    rows = sig.decode_levels(args).map do |arg|
      _, a, b = base.kernel_check(const("TwoNodes", arg))
      raw = sort([:max, arg, 0])
      "NODES #{a == raw} #{b == raw} #{a == sort(arg)} #{b == sort(arg)}"
    end
    expected = out.lines.grep(/^NODES /).map(&:strip)
    abort "parameter nodes: #{rows} vs #{expected}" unless rows == expected
    puts rows
  end

  def proposition_cases
    cases = { zero: 0, positive: 1, unknown: :u,
              imaxZero: [:imax, :u, 0], maxZero: [:max, [:imax, :u, 0], 0],
              unknownRight: [:imax, 0, :u], maxUnknown: [:max, :u, [:imax, :u, 0]] }
    cases.map do |label, level|
      checker = MiniLean::Checker.new
      type = const("P", :u)
      checker.polymorphic("P", [:u], sort(level))
      %w[p q].each { |name| checker.polymorphic(name, [:u], type) }
      equal = checker.kernel_is_def_eq?(const("p", :u), const("q", :u))
      accepted = accepts_theorem?(checker, type)
      "PROPSORT #{label} #{equal} #{accepted}"
    end
  end

  def accepts_theorem?(checker, type)
    checker.theorem("t", type, const("p", :u), levels: [:u])
    true
  rescue MiniLean::Error => error
    raise unless error.kind == :thmTypeIsNotProp
    false
  end

  def compare
    FileUtils.mkdir_p("tmp")
    parts = %w[Export TermTable Levels].map { |file| File.read("tools/#{file}.lean", encoding: "UTF-8") }
    File.write("tmp/RunLevels.lean", (["import Lean.CoreM"] + parts).join("\n"))
    out, status = Open3.capture2e("lean", "tmp/RunLevels.lean")
    abort out.lines.first(6).join unless status.success?
    compare_names(out)
    expected = out.lines.grep(/^PROPSORT /).map(&:strip)
    actual = proposition_cases
    abort "proposition sorts: #{actual} vs #{expected}" unless actual == expected
    puts actual
    cached = out.lines.grep(/^LEVELCACHE /).map(&:strip)
    actual = cache_cases
    abort "universe cache: #{actual} vs #{cached}" unless actual == cached
    puts cached
    merged = out.lines.grep(/^MERGE /).map(&:strip)
    actual = merge_cases
    abort "universe merge: #{actual} vs #{merged}" unless actual == merged
    puts merged
    compare_substitution(out)
    compare_parameter_nodes(out)
    compare_collision(out)
    deep = 2048.times.reduce(:u) { |level, _| [:succ, level] }
    replaced = MiniLean::Levels.replace(sort(deep), u: 1)
    scheme = 2048.times.reduce(sort(:u)) { |body, _| pi(sort(:u), body) }
    checker = MiniLean::Checker.new
    checker.polymorphic("Deep", [:u], scheme)
    result = checker.infer(const("Deep", 1))
    2048.times do
      abort "wrong domain" unless result.first == "pi" && result[1] == sort(1)
      result = result[2]
    end
    abort "deep scheme mismatch" unless result == sort(1) && out.lines.map(&:strip).include?("SCHEME true")
    abort "deep level mismatch" unless out.lines.map(&:strip).include?("DEEP true") && replaced == sort(2049)
    nested = 2048.times.reduce(:v) { |right, _| [:imax, :u, right] }
    bounds = %i[v u].map { |u| MiniLean::Levels.leq?(u, nested) }
    abort "deep bound mismatch" unless out.lines.map(&:strip).include?("BOUND #{bounds.join(' ')}")
    normalized = MiniLean::Levels.normal(nested)
    other = 2048.times.reduce(:w) { |right, _| [:imax, :u, right] }
    ordered = MiniLean::Levels.normal([:max, other, [:max, nested, [:succ, nested]]])
    expected_order = [:max, [:succ, nested], other]
    abort "deep order mismatch" unless out.lines.map(&:strip).include?("ORDER true") &&
                                       MiniLean::Levels.same_tree?(ordered, expected_order)
    abort "deep structural comparison failed" unless MiniLean::Levels.same_tree?(normalized, nested)
    2048.times do
      abort "unexpected imax layer" unless normalized in [:imax, :u, _]
      normalized = normalized.last
    end
    abort "deep imax mismatch" unless out.lines.map(&:strip).include?("IMAX true") && normalized == :v
    rows = out.lines.grep(/^LEVEL /).map do |line|
      _, data, bits = line.split
      level = Signature.new("probe", ["sort", JSON.parse(data)], %w[u v w]).type.last
      [level, bits]
    end
    size = 14 + 2 * 14**2 + 7
    abort "incomplete level matrix" unless rows.size == size && rows.all? { |_, bits| bits.size == 2 * size }
    rows.each do |a, bits|
      rows.each_with_index do |(b, _), i|
        actual = [MiniLean::Levels.equal?(a, b), accepts_field?(a, b)]
        expected = bits[2 * i, 2].chars.map { |bit| bit == "1" }
        abort "#{a.inspect} vs #{b.inspect}: #{actual} expected #{expected}" unless actual == expected
      end
    end
    puts "LEVEL #{rows.size**2} ordered pairs"
  end
end

LevelProbe.compare if $PROGRAM_NAME == __FILE__
