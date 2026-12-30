# frozen_string_literal: true

require_relative "names"
require_relative "levels"

module MiniLean
  # Lean 4.37.1 Expr.Data.hash の32bit値を計算する。
  # Leanのハッシュは比較の補助に使う値で、同じハッシュは構文同一性を保証しない。
  module ExprHash
    MASK32 = (1 << 32) - 1
    MASK64 = (1 << 64) - 1
    MURMUR64 = 0xc6a4a7935bd1e995

    module_function

    def compute(term, hashes = {}.compare_by_identity)
      raise ArgumentError, "hash memo must compare by identity" unless hashes.compare_by_identity?
      stack = [[term, false]]
      until stack.empty?
        node, ready = stack.pop
        next if hashes.key?(node)

        if ready
          hashes[node] = hash_node(node, hashes)
        else
          children = expression_children(node)
          stack << [node, true]
          children.reverse_each { |child| stack << [child, false] unless hashes.key?(child) }
        end
      end
      hashes.fetch(term)
    end

    def compute_level(level)
      values = {}.compare_by_identity
      stack = [[level, false]]
      until stack.empty?
        node, ready = stack.pop
        key = node
        next if values.key?(key)
        if ready
          values[key] = hash_level_node(node, values) & MASK32
        else
          children = level_children(node)
          stack << [node, true]
          children.reverse_each { |child| stack << [child, false] unless values.key?(child) }
        end
      end
      values.fetch(level) & MASK32
    end

    def hash_name(name)
      parts = Names.components(name.to_s)
      parts.reduce(1723) do |prefix, part|
        component_hash = if part.is_a?(Integer)
                           part < (1 << 64) ? part : 17
                         else
                           string_hash(part)
                         end
        mix64(prefix, component_hash)
      end
    end

    # FVarId, MVarId and LMVarId are single-field structures; deriving
    # Hashable mixes the field hash with constructor tag zero.
    def hash_id(name) = mix64(0, hash_name(name))

    def string_hash(value)
      bytes = value.encode(Encoding::UTF_8).b.bytes
      length = bytes.length
      h = (11 ^ ((length * MURMUR64) & MASK64)) & MASK64
      offset = 0
      while offset + 8 <= length
        k = 0
        8.times { |i| k |= bytes[offset + i] << (8 * i) }
        k = (k * MURMUR64) & MASK64
        k ^= k >> 47
        k = (k * MURMUR64) & MASK64
        h ^= k
        h = (h * MURMUR64) & MASK64
        offset += 8
      end
      remaining = length - offset
      if remaining.positive?
        remaining.times { |i| h ^= bytes[offset + i] << (8 * i) }
        h = (h * MURMUR64) & MASK64
      end
      h ^= h >> 47
      h = (h * MURMUR64) & MASK64
      (h ^ (h >> 47)) & MASK64
    end

    def hash_nat(value)
      raise ArgumentError, "expected a nonnegative integer" unless value.is_a?(Integer) && value >= 0
      return value & MASK64 if value.bit_length <= 64

      words = []
      rest = value
      while rest.positive?
        words << (rest & MASK64)
        rest >>= 64
      end
      words.drop(1).reduce(words.first) { |h, word| mix64(h, word) }
    end

    def mix64(first, second)
      k = (second * MURMUR64) & MASK64
      k ^= k >> 47
      k ^= MURMUR64
      (((first ^ k) * MURMUR64) & MASK64)
    end

    def mix32(first, second)
      k = (second * 0xcc9e2d51) & MASK32
      k ^= k >> 15
      k = (k * 0x1b873593) & MASK32
      h = (first ^ k) & MASK32
      h = ((h << 13) | (h >> 19)) & MASK32
      (h * 5 + 0xe6546b64) & MASK32
    end

    def hash_level_node(level, memo)
      case level
      when Integer
        raise ArgumentError, "expected a natural universe level" if level.negative?
        level.times.reduce(2221) { |h, _| mix64(2243, h) }
      when Symbol
        mix64(2239, hash_name(level.to_s))
      when Levels::Parameter
        mix64(2239, hash_name(level.name.to_s))
      when Array
        case level
        in [:succ, child]
          mix64(2243, memo.fetch(child))
        in [:max | :imax, left, right]
          tag = level[0] == :max ? 2251 : 2267
          mix64(tag, mix64(memo.fetch(left), memo.fetch(right)))
        in [:mvar, id]
          mix64(2237, hash_id(id))
        else
          raise ArgumentError, "invalid universe level #{level.inspect}"
        end
      else
        raise ArgumentError, "invalid universe level #{level.inspect}"
      end
    end

    def level_children(level)
      return [] if level.is_a?(Integer) || level.is_a?(Symbol) || level.is_a?(Levels::Parameter)
      case level
      in [:succ, child] then [child]
      in [:max | :imax, left, right] then [left, right]
      in [:mvar, _] then []
      else raise ArgumentError, "invalid universe level #{level.inspect}"
      end
    end

    def expression_children(term)
      case term
      in ["app", fn, arg] then [fn, arg]
      in ["lam" | "pi", domain, body, *_] then [domain, body]
      in ["let", type, value, body, *_] then [type, value, body]
      in ["mdata", _, body] then [body]
      in ["proj", _, _, body] then [body]
      else []
      end
    end

    def hash_node(term, memo)
      case term
      in ["var", Integer => index]
        mix64(7, index) & MASK32
      in ["fvar", name]
        mix64(13, hash_id(name)) & MASK32
      in ["mvar", name]
        mix64(17, hash_id(name)) & MASK32
      in ["sort", level]
        mix64(11, compute_level(level)) & MASK32
      in ["const", name, levels]
        mix64(5, mix64(hash_name(name), hash_list(levels) { |item| compute_level(item) })) & MASK32
      in ["app", fn, arg]
        mix32(memo.fetch(fn), memo.fetch(arg))
      in ["lam", domain, body, *_]
        mix32(mix32(29, memo.fetch(domain)), memo.fetch(body))
      in ["pi", domain, body, *_]
        mix32(mix32(31, memo.fetch(domain)), memo.fetch(body))
      in ["let", type, value, body, *tail]
        nondep = tail.length >= 2 && tail[1] == true
        seed = nondep ? 41 : 37
        mix32(mix32(mix32(seed, memo.fetch(type)), memo.fetch(value)), memo.fetch(body))
      in ["nat", Integer => value]
        mix64(3, hash_nat(value)) & MASK32
      in ["str", String => value]
        mix64(3, string_hash(value)) & MASK32
      in ["mdata", _, body]
        mix32(19, memo.fetch(body))
      in ["proj", name, Integer => index, body]
        mix32((mix64(23, mix64(hash_name(name), index & MASK64)) & MASK32), memo.fetch(body))
      else
        raise ArgumentError, "unsupported expression #{term.inspect}"
      end
    end

    def hash_list(items)
      items.reduce(7) { |h, item| mix64(h, yield(item)) }
    end
  end
end
