# frozen_string_literal: true

require_relative "../lib/comparison_cache"
require_relative "signature"

# Lean.Environment の subsumesInfo。独立したモジュールで同じ名前を
# 宣言したとき、片方の宣言でもう片方を置き換えられるかを判定する。
class ImportConflicts
  def initialize(groups)
    @groups = groups
    @types = {}.compare_by_identity
    @comparison = MiniLean::ComparisonCache.new
  end

  def resolve(name, entries)
    winner = entries.first
    entries.drop(1).each do |candidate|
      if subsumes?(candidate, winner)
        winner = candidate
      elsif !subsumes?(winner, candidate)
        raise "conflicting declaration: #{name}"
      end
    end
    winner
  end

  # 内部の衝突検査を通った後、公開される候補だけでもう一度選ぶ。
  # 同じ命題なら証明付きの定理が公理に優先し、同じ種類なら後の候補が残る。
  def public_candidate(entries)
    visible = entries.reject { |entry| entry["visibility"] == "hidden" }
    visible.reverse_each.find do |entry|
      entry["kind"] == "theorem" && entry.fetch("visibility", "full") == "full"
    end || visible.last
  end

  def type_of(entry)
    @types[entry] ||= Signature.new(entry.fetch("name"), entry.fetch("type"),
                                    entry.fetch("levels"), nodes: entry["nodes"]).type
  end

  # 再検査環境では採用した宣言の宇宙パラメーター名をそのまま保つ。
  # 衝突候補は同じ名前・順序のパラメーター列でのみ統合できるため、ここで置換しない。
  # Levels.replace の恒等置換も表現を変える場合がある。
  def type_for_replay(entry, target_levels)
    source_levels = entry.fetch("levels")
    unless source_levels == target_levels
      raise "universe parameter mismatch for #{entry.fetch('name')}"
    end
    type = Signature.new(entry.fetch("name"), entry.fetch("type"), source_levels,
                         nodes: entry["nodes"], preserve_levels: true).type
    type
  end

  private

  def subsumes?(candidate, previous)
    return false unless candidate["levels"] == previous["levels"]
    return false unless @comparison.alpha_equal?(type_of(candidate), type_of(previous))

    name = candidate.fetch("name")
    case [candidate["kind"], previous["kind"]]
    in ["theorem", "theorem"]
      candidate.fetch("group", [name]) == previous.fetch("group", [name])
    in ["theorem", "axiom"]
      candidate.fetch("group", [name]) == [name] && !previous["unsafe"]
    in ["axiom", "axiom"]
      !!candidate["unsafe"] == !!previous["unsafe"] && proposition_shape?(type_of(candidate))
    else
      false
    end
  end

  # isPropCheap は定義を展開しない。外側の Π を外した先が P x₁ … xₙ で、
  # P の宣言からちょうど n 個の Π を外すと Prop になる場合だけ認める。
  def proposition_shape?(type)
    type = type[2] while type.first == "pi"
    arity = 0
    while type.first == "app"
      arity += 1
      type = type[1]
    end
    return false unless type.first == "const"

    declaration = @groups[type[1]]&.first&.last
    return false unless declaration

    result = type_of(declaration)
    arity.times do
      return false unless result.first == "pi"
      result = result[2]
    end
    result == ["sort", 0]
  end
end
