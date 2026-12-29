# frozen_string_literal: true

module MiniLean
  # 宇宙レベルを基底と加算分に分けて、公式カーネルの順序で正規化する。
  module Levels
    module_function

    def succ(u) = u.is_a?(Integer) ? u + 1 : [:succ, u]
    def imax(u, v)
      return make_max(u, v) if positive?(v)
      return v if v == 0 || u == 0 || u == 1 || u == v
      [:imax, u, v]
    end

    def params(level)
      case level
      in Integer if level >= 0 then []
      in Symbol then [level]
      in [:mvar, String | Symbol] then []
      in [:succ, a] then params(a)
      in [:max | :imax, a, b] then params(a) | params(b)
      else raise Error, "invalid universe #{level.inspect}"
      end
    end

    # 未解決の宇宙レベルはパラメータとは別物。宣言への登録時に検出する。
    def has_mvar?(level)
      return false unless level.is_a?(Array)
      case level.first
      when :mvar then true
      when :succ then has_mvar?(level[1])
      when :max, :imax then has_mvar?(level[1]) || has_mvar?(level[2])
      else false
      end
    end

    def offset(level)
      n = 0
      while level.is_a?(Array) && level.first == :succ
        n += 1
        level = level.last
      end
      level.is_a?(Integer) ? [0, n + level] : [level, n]
    end

    def plus(level, amount)
      return level + amount if level.is_a?(Integer)
      amount.times { level = [:succ, level] }
      level
    end

    def maximum?(a) = a.is_a?(Array) && a.first == :max
    def imax?(a) = a.is_a?(Array) && a.first == :imax

    def positive?(a)
      return positive?(a[1]) || positive?(a[2]) if maximum?(a)
      return positive?(a[2]) if imax?(a)
      offset(a).last.positive?
    end

    def components(a)
      maximum?(a) ? components(a[1]) + components(a[2]) : [a]
    end

    def order(level)
      base, k = offset(level)
      case base
      in 0 then [0, k]
      in Symbol then [4, base.to_s, k]
      in [:mvar, name] then [5, name.to_s, k]
      in [op, a, b] then [op == :max ? 2 : 3, order(a), order(b), k]
      end
    end

    # max は同じ基底ごとに最大の加算分を残し、外側の succ を各項に配る。
    def normalize_max(level, extra)
      amounts = {}
      components(level).each do |part|
        components(normal(part)).each do |term|
          base, k = offset(term)
          amounts[base] = [amounts.fetch(base, 0), k].max
        end
      end
      if amounts.key?(0) && amounts.any? { |base, k| base != 0 && k >= amounts[0] }
        amounts.delete(0)
      end
      terms = amounts.keys.sort_by { |base| order(base) }.map { |base| plus(base, amounts[base] + extra) }
      # 公式の mk_max(buffer) は末尾の二項から始めて右結合で組み立てる。
      terms.reverse_each.reduce { |right, left| make_max(left, right) }
    end

    # imax から生じる max はその場で構築する。再度の並べ替えは行わない。
    def make_max(a, b)
      return b if a == 0 || a == b || (maximum?(b) && b.drop(1).include?(a))
      return a if b == 0 || (maximum?(a) && a.drop(1).include?(b))
      x, i = offset(a)
      y, j = offset(b)
      x == y ? (i > j ? a : b) : [:max, a, b]
    end

    def normal(level)
      base, k = offset(level)
      return normalize_max(base, k) if maximum?(base)
      return plus(base, k) unless imax?(base)

      a = normal(base[1])
      b = normal(base[2])
      return plus(make_max(a, b), k) if positive?(b)
      return plus(b, k) if b == 0 || a == 0 || a == 1 || a == b

      plus([:imax, a, b], k)
    end

    def equal?(a, b) = a == b || normal(a) == normal(b)

    def leq?(left, right)
      a = normal(left)
      b = normal(right)
      return true if a == b || a == 0
      return leq?(a[1], b) && leq?(a[2], b) if maximum?(a)
      return true if maximum?(b) && (leq?(a, b[1]) || leq?(a, b[2]))
      return leq?(a[1], b) && leq?(a[2], b) if imax?(a)
      return leq?(a, b[2]) if imax?(b)

      x, i = offset(a)
      y, j = offset(b)
      return i <= j if x == y || x == 0
      i == j && i.positive? && leq?(x, y)
    end

    def replace(tree, mapping, memo = {}.compare_by_identity)
      return tree if mapping.empty?
      return tree unless tree.is_a?(Array)
      return memo[tree] if memo.key?(tree)

      memo[tree] = replace_node(tree, mapping, memo)
    end

    def replace_node(tree, mapping, memo)
      # 宇宙変数は Sort の引数か定数の宇宙引数にだけ現れる。
      # [:succ, :succ] の先頭は演算子、後ろは利用者が付けた変数名。
      case tree
      in ["sort", level] then ["sort", replace_level(level, mapping)]
      in ["const", name, levels]
        ["const", name, levels.map { |u| replace_level(u, mapping) }]
      in Array then tree.map { |child| replace(child, mapping, memo) }
      else tree
      end
    end

    def replace_level(level, mapping)
      return mapping.fetch(level, level) unless level.is_a?(Array)

      return level if params(level).empty?

      op, *args = level
      a, b = args.map { |u| replace_level(u, mapping) }
      return succ(a) if op == :succ
      op == :max ? make_max(a, b) : imax(a, b)
    end
  end
end
