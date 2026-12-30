# frozen_string_literal: true

require "json"
require "open3"
require_relative "../lib/checker"
require_relative "../lib/levels"

module LevelsParityProbe
  module_function

  def cases
    u, v, w = :u, :v, :w
    hole_u, hole_v = [:mvar, "u"], [:mvar, "v"]
    complex_names = %i[a z].map(&:to_sym) + [
      :"a.a", :"a.2", :"a.10", :"«a.b»", :"a.«2»", :"«»", :"«λ»", :"3"
    ]
    atoms = [0, 1, 2, u, v, w, [:succ, u], [:imax, u, v], [:max, u, v],
             hole_u, hole_v, [:succ, hole_u], [:imax, hole_u, u], [:max, u, hole_v]]
    atoms.concat(complex_names)
    atoms << [:mvar, "a.2"]
    levels = atoms.dup
    atoms.each_index do |i|
      a = atoms[i]
      b = atoms[(i * 5 + 3) % atoms.length]
      levels << [:max, a, b] << [:imax, a, b] << [:succ, [:max, a, b]]
    end
    left_imax = :"deep.0"
    (1..24).each { |i| left_imax = [:imax, left_imax, "deep.#{i}".to_sym] }
    right_imax = :"tail.24"
    (0..23).to_a.reverse_each { |i| right_imax = [:imax, "tail.#{i}".to_sym, right_imax] }
    levels.concat([
      [:imax, u, [:max, v, w]], [:max, [:imax, u, v], [:imax, v, w]],
      [:imax, u, [:imax, v, w]], [:imax, [:max, u, v], w], [:succ, [:imax, u, v]],
      [:max, [:succ, u], [:succ, v]], [:max, [:imax, hole_u, v], [:imax, u, hole_v]],
      [:imax, [:max, u, hole_u], [:max, v, hole_v]], left_imax, right_imax,
      [:max, left_imax, right_imax]
    ])
    # Raw Level.imax u 1 versus mkLevelIMax' u 1, which returns a direct Max.
    levels.concat([[:imax, :u, 1], [:max, :u, 1]])
    levels
  end

  def decode_level(encoded)
    case encoded
    in Integer then encoded
    in ["param", String => name] then name.to_sym
    in ["mvar", String => name] then [:mvar, name]
    in ["succ", child] then MiniLean::Levels.succ(decode_level(child))
    in ["max" | "imax" => op, left, right] then [op.to_sym, decode_level(left), decode_level(right)]
    else raise "unsupported native level #{encoded.inspect}"
    end
  end

  def ruby_defeq_with_heartbeat(checker, left, right, max_heartbeat)
    counter = MiniLean::Budget::Counter.new(0)
    result = checker.with_limits(max_heartbeats: max_heartbeat, counter: counter) do
      checker.kernel_is_def_eq?(left, right)
    end
    result ? 1 : 2
  rescue MiniLean::HeartbeatExceeded
    0
  end

  def compare!(binary: ENV.fetch("LEAN_LEVELS_NATIVE", File.expand_path("../tmp/levels_native.exe", __dir__)))
    output, status = Open3.capture2(binary)
    raise "official C++ level probe failed (#{status.exitstatus}): #{output.lines.first(8).join}" unless status.success?
    line = output.lines.find { |row| row.start_with?("LEVELPARITY ") } or raise "missing official level result"
    official = JSON.parse(line.delete_prefix("LEVELPARITY "))
    subst_line = output.lines.find { |row| row.start_with?("LEVELSUBST ") } or
      raise "missing official universe substitution results"
    substitutions = JSON.parse(subst_line.delete_prefix("LEVELSUBST "))
    unless substitutions.length == 35 && substitutions.all? { |row| row.length == 8 }
      raise "official substitution matrix has unexpected shape: #{substitutions.length} rows"
    end
    substitution_normalization_differences = []
    substitution_api_differences = []
    substitutions.each_with_index do |(raw_json, u_json, v_json, w_json, lean_result_json, kernel_result_json, lean_normal_json, kernel_normal_json), i|
      raw = decode_level(raw_json)
      mapping = { u: decode_level(u_json), v: decode_level(v_json), w: decode_level(w_json) }
      expected = decode_level(kernel_result_json)
      actual = MiniLean::Levels.replace_level(raw, mapping)
      unless MiniLean::Levels.same_tree?(actual, expected)
        raise "substitution case #{i} mismatch: #{raw.inspect} with #{mapping.inspect}: Ruby #{actual.inspect}, C++ instantiate #{expected.inspect}"
      end
      lean_result = decode_level(lean_result_json)
      substitution_api_differences << [raw, mapping, lean_result, expected] unless
        MiniLean::Levels.same_tree?(lean_result, expected)
      lean_normal = decode_level(lean_normal_json)
      kernel_normal = decode_level(kernel_normal_json)
      unless MiniLean::Levels.same_tree?(MiniLean::Levels.normal(actual), kernel_normal)
        raise "substitution case #{i} C++ normalized mismatch"
      end
      unless MiniLean::Levels.same_tree?(lean_normal, kernel_normal)
        # Lean's high-level normalize and kernel normalize can choose distinct trees
        # for raw IMax cases. Record this known API difference without hiding it.
        substitution_normalization_differences << [raw, mapping, lean_normal, kernel_normal]
      end
    end
    native_budget = output.lines.filter_map do |row|
      match = row.match(/\ALEVELBUDGET (same|raw-imax-smart-max) (\d+)\s*\z/)
      [match[1], match[2].to_i] if match
    end.to_h
    expected_budget = { "same" => 1, "raw-imax-smart-max" => 2 }
    unless native_budget == expected_budget
      raise "standalone Level.is_equivalent heartbeat check mismatch: #{native_budget.inspect}"
    end
    native_defeq_budget = output.lines.filter_map do |row|
      match = row.match(/\ALEVELDEFBUDGET (sort|const) (\d+) (\d+)\s*\z/)
      [[match[1], match[2].to_i], match[3].to_i] if match
    end.to_h
    expected_defeq_budget = (1..6).to_h do |limit|
      [["sort", limit], 1]
    end.merge((1..6).to_h do |limit|
      [["const", limit], limit >= 5 ? 1 : 0]
    end)
    checker = MiniLean::Checker.new
    checker.polymorphic("Budgeted", [:u], ["sort", [:succ, :u]])
    ruby_defeq_budget = (1..6).to_h do |limit|
      [["sort", limit], ruby_defeq_with_heartbeat(
        checker, ["sort", [:max, :u, 0]], ["sort", :u], limit)]
    end.merge((1..6).to_h do |limit|
      [["const", limit], ruby_defeq_with_heartbeat(
        checker, ["const", "Budgeted", [[:max, :u, 0]]], ["const", "Budgeted", [:u]], limit)]
    end)
    unless native_defeq_budget == expected_defeq_budget && ruby_defeq_budget == native_defeq_budget
      raise "sort/constant defeq heartbeat boundary mismatch: #{native_defeq_budget.inspect}"
    end
    inputs = cases
    raise "official input count differs: #{official.length} vs #{inputs.length}" unless official.length == inputs.length

    normalized_count = 0
    lean_port_normalization_differences = []
    lean_port_order_differences = []
    lean_port_order_difference_count = 0
    relation_count = 0
    official.each_with_index do |(raw_json, lean_normal_json, kernel_normal_json, pairs), i|
      raw = inputs[i]
      raise "case #{i} input differs: #{raw.inspect} vs #{raw_json.inspect}" unless decode_level(raw_json) == raw
      expected_normal = decode_level(kernel_normal_json)
      actual_normal = MiniLean::Levels.normal(raw)
      unless MiniLean::Levels.same_tree?(actual_normal, expected_normal)
        raise "case #{i} C++ normalization mismatch: #{raw.inspect}: Ruby #{actual_normal.inspect}, kernel #{expected_normal.inspect}"
      end
      lean_normal = decode_level(lean_normal_json)
      unless MiniLean::Levels.same_tree?(expected_normal, lean_normal)
        lean_port_normalization_differences << [raw, expected_normal, lean_normal]
      end
      normalized_count += 1

      inputs.each_with_index do |other, j|
        native_bits, lean_eq, lean_geq, lean_reverse_geq = pairs.fetch(j)
        native_eq = (native_bits & 1) != 0
        native_geq = (native_bits & 2) != 0
        native_reverse_geq = (native_bits & 4) != 0
        raise "Kernel.isDefEq and C++ is_equivalent disagree at #{i},#{j}" unless lean_eq == native_eq
        # The high-level Level.geq implementation and C++ level.cpp can use different normal-form orders.
        if lean_geq != native_geq || lean_reverse_geq != native_reverse_geq
          lean_port_order_difference_count += 1
          if lean_port_order_differences.length < 4
            lean_port_order_differences << [raw, other, [native_geq, native_reverse_geq], [lean_geq, lean_reverse_geq]]
          end
        end
        ruby_eq = MiniLean::Levels.equal?(raw, other)
        ruby_geq = MiniLean::Levels.leq?(other, raw)
        ruby_reverse_geq = MiniLean::Levels.leq?(raw, other)
        actual = [ruby_eq, ruby_geq, ruby_reverse_geq]
        expected = [native_eq, native_geq, native_reverse_geq]
        unless actual == expected
          raise "pair #{i},#{j} mismatch for #{raw.inspect} and #{other.inspect}: Ruby #{actual.inspect}, C++ level.cpp #{expected.inspect}"
        end
        relation_count += 1
      end
    end
    puts "公式 C++ level.cpp と Ruby が一致: #{normalized_count}正規化、#{relation_count}組"
    puts "公式 C++ instantiate と Ruby の宇宙代入が一致: #{substitutions.length}件"
    puts "高水準 Level.instantiateParams と C++ instantiate の構文差: #{substitution_api_differences.length}件"
    puts "代入後の Lean Level.normalize / C++ normalize 構文差: #{substitution_normalization_differences.length}件"
    puts "代入 API 差の例: #{substitution_api_differences.first.inspect}" unless substitution_api_differences.empty?
    puts "Lean Level.normalize と C++ normalize の構文差: #{lean_port_normalization_differences.length}件"
    puts "Lean Level.geq と C++ is_geq の判定差: #{lean_port_order_difference_count}件"
    puts "C++ Level.is_equivalent は超過済み heartbeat 下でも完了"
    puts "C++ sort / constant defeq の heartbeat 境界: sort=1, constant=5"
    puts "正規化差の例: #{lean_port_normalization_differences.first(2).inspect}" unless lean_port_normalization_differences.empty?
    puts "順序差の例: #{lean_port_order_differences.first(2).inspect}" unless lean_port_order_differences.empty?
    true
  end
end

LevelsParityProbe.compare! if $PROGRAM_NAME == __FILE__
