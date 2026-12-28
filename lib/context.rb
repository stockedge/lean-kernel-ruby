# frozen_string_literal: true

module MiniLean
  module Context
    # 開いた項を調べるための局所仮定。ブロックを抜けたら名前は無効になる。
    def assuming(type, value = nil)
      universe(type)
      check(value, type) unless value.nil?
      x = ["fvar", Object.new]
      @locals[x] = [type, value]
      begin
        yield x
      ensure
        @locals.delete(x)
      end
    end

    private

    def closed_declaration!
      raise Error, "local context is not empty" unless @locals.empty?
    end

    def local_entry(term)
      @locals.fetch(term) { raise Error, "unknown free variable" }
    end
  end
end
