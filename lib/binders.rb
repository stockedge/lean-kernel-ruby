# frozen_string_literal: true

module MiniLean
  module Terms
    def proj(name, index, term) = ["proj", name, index, term]
    def string(text) = ["str", text]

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
      return var(depth) if term == x
      case term
      in ["pi" | "lam" => tag, a, b, *]
        [tag, abstract_local(a, x, depth), abstract_local(b, x, depth + 1), *term.drop(3)]
      in ["app", f, a]
        app(abstract_local(f, x, depth), abstract_local(a, x, depth))
      in ["mdata", data, body]
        ["mdata", data, abstract_local(body, x, depth)]
      in ["proj", name, i, t]
        proj(name, i, abstract_local(t, x, depth))
      in ["let", a, v, b, *]
        bind(abstract_local(a, x, depth), abstract_local(v, x, depth),
             abstract_local(b, x, depth + 1), name: term[4], nondep: term[5])
      else term
      end
    end

    # Π の列を開く。後ろの型が前の変数を参照できる。
    def telescope(type)
      fields = []
      loop do
        type = yield(type) if block_given?
        break unless type.first == "pi"
        x = local
        fields << [x, consume_type_annotations(type[1]), *type.drop(3)]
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
