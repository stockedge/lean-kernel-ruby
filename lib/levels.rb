# frozen_string_literal: true

module MiniLean
  # レベルを「定数と u+k の最大値」に変換する。
  # imax の右辺が 0 かどうかは変数のゼロ／正の割り当てだけで決まる。
  module Levels
    module_function

    def succ(u) = u.is_a?(Integer) ? u + 1 : [:succ, u]
    def imax(u, v)
      return 0 if v == 0
      return [u, v].max if [u, v].all?(Integer)
      [:imax, u, v]
    end

    def params(level)
      case level
      in Integer if level >= 0 then []
      in Symbol then [level]
      in [:succ, a] then params(a)
      in [:max | :imax, a, b] then params(a) | params(b)
      else raise Error, "invalid universe #{level.inspect}"
      end
    end

    def normal(level, positive)
      case level
      in Integer then { nil => level }
      in Symbol then positive.include?(level) ? { level => 0 } : { nil => 0 }
      in [:succ, a] then normal(a, positive).transform_values(&:succ)
      in [op, a, b]
        right = normal(b, positive)
        return right if op == :imax && right == { nil => 0 }
        normal(a, positive).merge(right) { |_, m, n| [m, n].max }
      end
    end

    def leq?(a, b)
      vars = params(a) | params(b)
      (0..vars.size).all? do |count|
        vars.combination(count).all? do |positive|
          right = normal(b, positive)
          floor = right.map { |var, k| var ? k + 1 : k }.max
          normal(a, positive).all? do |var, k|
            var ? right.fetch(var, -1) >= k : floor >= k
          end
        end
      end
    end

    def equal?(a, b) = a == b || (leq?(a, b) && leq?(b, a))

    def replace(tree, mapping, memo = {}.compare_by_identity)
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

      op, *args = level
      [op, *args.map { |u| replace_level(u, mapping) }]
    end
  end
end
