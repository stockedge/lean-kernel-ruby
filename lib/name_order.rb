# frozen_string_literal: true

require_relative "names"

module MiniLean
  # Lean 4.37.1 の name_map は name::quick_cmp でキーを並べる。
  # Ruby の Hash の挿入順や、プロセスごとに変化する String#hash には依存しない。
  module NameOrder
    module_function

    MASK = (1 << 64) - 1
    FACTOR = 0xc6a4a7935bd1e995

    def multiply(word) = (word * FACTOR) & MASK
    def fold(word) = word ^ (word >> 47)

    # Lean の文字列ハッシュは UTF-8 バイト列に対する MurmurHash64A。
    # 64 ビットのリトルエンディアン環境で、最後の端数は下位バイトに詰める。
    def string_hash(text)
      value = 11 ^ multiply(text.bytesize)
      text.unpack("Q<*").each do |word|
        mixed = multiply(fold(multiply(word)))
        value = multiply(value ^ mixed)
      end
      tail = text.bytesize % 8
      if tail.positive?
        bytes = text.byteslice(-tail, tail).b
        value = multiply(value ^ bytes.ljust(8, "\0").unpack1("Q<"))
      end
      fold(multiply(fold(value)))
    end

    # Name.hash は匿名の根から順に各成分を mixHash で結合する。
    def hash64(name)
      hash_parts(Names.components(name))
    end

    def hash_parts(parts)
      parts.reduce(1723) do |prefix, part|
        code = part.is_a?(String) ? string_hash(part) : (part <= MASK ? part : 17)
        multiply(prefix ^ fold(multiply(code)) ^ FACTOR)
      end
    end

    # C++ の unsigned に合わせて下位 32 ビットを使い、同値なら名前で決める。
    def key(name)
      parts = Names.components(name)
      path = parts.map { |part| [part.is_a?(Integer) ? 0 : 1, part] }
      [hash_parts(parts) & 0xffffffff, path]
    end
  end
end
