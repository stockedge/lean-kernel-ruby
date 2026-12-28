# frozen_string_literal: true

require_relative "diagnostics"

module MiniLean
  # JSON と同じ木。束縛名を捨て、最も近い束縛を 0 と数える。
  module Terms
    def var(i) = ["var", i]
    def sort(u) = ["sort", u]
    def const(name, *levels) = ["const", name, levels]
    def nat(n) = ["nat", n]
    def lam(domain, body) = ["lam", domain, body]
    def pi(domain, body) = ["pi", domain, body]
    def bind(type, value, body, name: nil)
      term = ["let", type, value, body]
      term << name unless name.nil?
      term
    end
    def app(fn, *args) = args.reduce(fn) { |f, a| ["app", f, a] }

    # depth は根からここまでに通過した束縛の数。
    def map_vars(term, depth = 0, memo = {}, &visit)
      return term if memo[:skip_bound] && @comparisons&.closed_at?(term, depth)
      # 同じノードでも、束縛の深さが違えば置換結果が違う。
      layer = memo[depth] ||= {}.compare_by_identity
      return layer[term] if layer.key?(term)

      layer[term] = transform_vars(term, depth, memo, &visit)
    end

    private def transform_vars(term, depth, memo, &visit)
      case term
      in ["var", i]
        result = visit.call(i, depth)
        result == term ? term : result
      in ["mdata", data, body]
        child = map_vars(body, depth, memo, &visit)
        child.equal?(body) ? term : ["mdata", data, child]
      in ["proj", name, i, value]
        child = map_vars(value, depth, memo, &visit)
        child.equal?(value) ? term : proj(name, i, child)
      in ["app" | "lam" | "pi" => tag, a, b]
        left = map_vars(a, depth, memo, &visit)
        right = map_vars(b, tag == "app" ? depth : depth + 1, memo, &visit)
        return term if left.equal?(a) && right.equal?(b)
        [tag, left, right]
      in ["let", a, v, b, *]
        type = map_vars(a, depth, memo, &visit)
        value = map_vars(v, depth, memo, &visit)
        body = map_vars(b, depth + 1, memo, &visit)
        return term if type.equal?(a) && value.equal?(v) && body.equal?(b)
        bind(type, value, body, name: term[4])
      else term
      end
    end

    def shift(term, amount)
      return term if amount.zero?
      map_vars(term, 0, { skip_bound: true }) { |i, depth| var(i < depth ? i : i + amount) }
    end

    # 引数を左から並べる。最後の引数が最も内側の束縛に対応する。
    def substitute_many(body, arguments)
      return body if arguments.empty?
      return substitute(body, arguments.first) if arguments.one?

      count = arguments.size
      shifted = {}
      map_vars(body, 0, { skip_bound: true }) do |i, depth|
        offset = i - depth
        next var(i) if offset.negative?
        next var(i - count) if offset >= count

        position = count - 1 - offset
        shifted[[position, depth]] ||= shift(arguments.fetch(position), depth)
      end
    end

    # 一番内側の束縛を一つ取り除く。外側の変数は一段近くなる。
    def substitute(body, value)
      shifted = {}
      map_vars(body, 0, { skip_bound: true }) do |i, depth|
        if i < depth
          var(i)
        elsif i == depth
          shifted[depth] ||= shift(value, depth)
        else
          var(i - 1)
        end
      end
    end
  end
end
