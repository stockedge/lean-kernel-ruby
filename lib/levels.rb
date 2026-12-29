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

    # 子を左から先に処理し、親の計算に使う。共有された部分は一度だけ訪れる。
    def each_level(root)
      seen = {}.compare_by_identity
      stack = [root]
      until stack.empty?
        level = stack.last
        if seen.key?(level)
          stack.pop
          next
        end
        case level
        in [:succ, a]
          stack << a unless seen.key?(a)
        in [:max | :imax, a, b]
          stack << b unless seen.key?(b)
          stack << a unless seen.key?(a)
        in [:mvar, String | Symbol] | Symbol
          # 変数名は子のレベルではない。
        in Integer if level >= 0
          # 数値は葉。
        else raise Error, "invalid universe #{level.inspect}"
        end
        next unless stack.last.equal?(level)

        yield level
        seen[level] = true
        stack.pop
      end
    end

    def params(level)
      return [] if level.is_a?(Integer) && level >= 0
      return [level] if level.is_a?(Symbol)

      names = []
      each_level(level) { |part| names << part if part.is_a?(Symbol) }
      names
    end

    # 未解決の宇宙レベルはパラメータとは別物。宣言への登録時に検出する。
    def has_mvar?(level)
      return false unless level.is_a?(Array)
      each_level(level) do |part|
        return true if part.is_a?(Array) && part.first == :mvar
      end
      false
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

    # max(x, x) = x なので、共有された枝は最初の一回だけ展開する。
    def components(root)
      return [root] unless maximum?(root)

      parts = []
      seen = {}.compare_by_identity
      stack = [root]
      until stack.empty?
        level = stack.pop
        next if seen.key?(level)

        seen[level] = true
        if maximum?(level)
          stack.push(level[2], level[1])
        else
          parts << level
        end
      end
      parts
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

      # パラメータを含まない部分は正規化せず、元の形を保つ。
      changed = {}.compare_by_identity
      each_level(level) do |part|
        if part.is_a?(Symbol)
          changed[part] = mapping.fetch(part, part)
          next
        end
        next unless part.is_a?(Array) && part.first != :mvar
        op, left, right = part
        next unless changed.key?(left) || changed.key?(right)

        a = changed.fetch(left, left)
        b = changed.fetch(right, right)
        changed[part] = case op
                        when :succ then succ(a)
                        when :max then make_max(a, b)
                        when :imax then imax(a, b)
                        end
      end
      changed.fetch(level, level)
    end
  end
end
