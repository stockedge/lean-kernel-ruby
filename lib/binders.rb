# frozen_string_literal: true

module MiniLean
  module Terms
    def proj(name, index, term) = ["proj", name, index, term]

    # Lean の String は UTF-8。File.binread の結果だけは文字コードが
    # 付いていないので、バイトを変えずに UTF-8 として検査する。
    def string(text)
      raise Error, "expected a Ruby String" unless text.is_a?(String)

      utf8 = if text.encoding == Encoding::BINARY
               text.dup.force_encoding(Encoding::UTF_8)
             else
               text.encode(Encoding::UTF_8)
             end
      raise Error, "invalid UTF-8 string literal" unless utf8.valid_encoding?

      ["str", utf8.freeze]
    rescue EncodingError => error
      raise Error, "cannot convert string literal to UTF-8: #{error.message}"
    end

    # 左結合した ((f x) y) を f と [x, y] に戻す。
    def spine(term)
      args = []
      while term.first == "app"
        args.unshift(term[2])
        term = term[1]
      end
      [term, args]
    end

    # 束縛を組み立てる間だけ、一意な札を変数名として使う。
    def local = ["local", Object.new]
    def forall(type, &block) = binder("pi", type, &block)
    def lambda_of(type, &block) = binder("lam", type, &block)

    def binder(tag, type)
      x = local
      [tag, type, abstract_local(yield(x), x)]
    end

    def abstract_local(term, x, depth = 0)
      rewrite_atoms(term, depth, {}) do |atom, current|
        atom == x ? var(current) : atom
      end
    end

    # Π の列を開く。後ろの型が前の変数を参照できる。
    def telescope(type, limit: nil)
      fields = []
      loop do
        break if fields.size == limit
        type = yield(type) if block_given?
        break unless type.first == "pi"
        x = local
        domain = consume_type_annotations(type[1])
        # 帰納型の検査中は、後続の型を簡約する再帰子が x の型を参照する。
        @binder_types[x] = domain if @binder_types
        fields << [x, domain, *type.drop(3)]
        type = substitute(type[2], x)
      end
      [fields, type]
    end

    # 帰納型の局所変数を作るとき、型の外側に連なる引数注釈だけを外す。
    def consume_type_annotations(type)
      loop do
        case type
        in ["app", ["const", "outParam" | "semiOutParam", _], inner]
          type = inner
        in ["app", ["app", ["const", "optParam" | "autoParam", _], inner], _]
          type = inner
        else
          return type
        end
      end
    end

    def close(fields, result, tag = "pi")
      fields.reverse_each do |x, type, name, info|
        result = binding_term(tag, type, abstract_local(result, x), name, info || :default)
      end
      result
    end
  end
end
