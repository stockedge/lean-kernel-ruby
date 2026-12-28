# frozen_string_literal: true

module MiniLean
  # 対象は Lean 4.37.1 の 64 ビット版。小さい自然数も 1 ワードを占める。
  module NatSize
    DEFAULT_BYTES = 128 * 1024 * 1024
    UINT_MAX = (1 << 32) - 1

    def self.configured_bytes
      raw = ENV["LEAN_NAT_MAX_SIZE"]
      return DEFAULT_BYTES unless raw&.match?(/\A\s*[+-]?\d+\z/)

      # 公式版の strtoull と同様に符号なし 64 ビットで読み取る。
      value = Integer(raw, 10)
      mask = (1 << 64) - 1
      value.abs > mask ? mask : value & mask
    end

    private

    def nat_bytes(n)
      words = (n.bit_length + 63) / 64
      [words, 1].max * 8
    end

    def check_nat_bytes(bytes)
      raise Error, "numeric reduction too large (LEAN_NAT_MAX_SIZE)" if bytes > @nat_max_bytes
    end

    def checked_nat(n)
      check_nat_bytes(nat_bytes(n))
      nat(n)
    end

    # 実際に整数を確保する前に、公式と同じ上界で判定する。
    def check_growth(name, base, count)
      return if name == "Nat.shiftLeft" && base.zero?
      raise Error, "#{name} count exceeds UInt32" if count > UINT_MAX

      if name == "Nat.pow"
        check_nat_bytes(nat_bytes(base) * count) if base > 1
      else
        check_nat_bytes(nat_bytes(base) + count / 8 + 1)
      end
    end
  end
end
