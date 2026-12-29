# frozen_string_literal: true

module MiniLean
  # 対象は Lean 4.37.1 の 64 ビット版。小さい自然数も 1 ワードを占める。
  module NatSize
    DEFAULT_BYTES = 128 * 1024 * 1024
    UINT_MAX = (1 << 32) - 1

    def self.parse_bytes(raw)
      return DEFAULT_BYTES unless raw&.match?(/\A\s*[+-]?\d+\z/)

      # 公式版の strtoull と同様に符号なし 64 ビットで読み取る。
      value = Integer(raw, 10)
      mask = (1 << 64) - 1
      value.abs > mask ? mask : value & mask
    end

    # initialize_type_checker と同様、読み込み後の環境変数の変更は反映しない。
    STARTUP_BYTES = parse_bytes(ENV["LEAN_NAT_MAX_SIZE"])
    def self.configured_bytes = STARTUP_BYTES

    private

    def nat_bytes(n)
      words = (n.bit_length + 63) / 64
      [words, 1].max * 8
    end

    def check_nat_bytes(bytes)
      return if bytes <= @nat_max_bytes

      raise Error, "the kernel refused a `Nat` numeral because its size exceeds the maximum; " \
                   "increase the LEAN_NAT_MAX_SIZE environment variable to allow it"
    end

    def checked_nat(n)
      check_nat_bytes(nat_bytes(n))
      nat(n)
    end

    # 実際に整数を確保する前に、公式と同じ上界で判定する。
    def check_growth(name, base, count)
      return if name == "Nat.shiftLeft" && base.zero?
      if count > UINT_MAX
        raise Error, "the kernel refused to evaluate `#{name}` because its second argument " \
                     "does not fit in a 32-bit unsigned integer"
      end

      if name == "Nat.pow"
        return if base <= 1 || nat_bytes(base) * count <= @nat_max_bytes

        raise Error, "the kernel refused to evaluate `Nat.pow` because the result would exceed " \
                     "the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it"
      else
        check_nat_bytes(nat_bytes(base) + count / 8 + 1)
      end
    end
  end
end
