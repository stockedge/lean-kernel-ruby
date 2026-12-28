# frozen_string_literal: true

module MiniLean
  class Error < StandardError; end

  # JSON と同じ木。束縛名を捨て、最も近い束縛を 0 と数える。
  module Terms
    def var(i) = ["var", i]
    def sort(u) = ["sort", u]
    def const(name, *levels) = ["const", name, levels]
    def nat(n) = ["nat", n]
    def lam(domain, body) = ["lam", domain, body]
    def pi(domain, body) = ["pi", domain, body]
    def bind(type, value, body) = ["let", type, value, body]
    def app(fn, *args) = args.reduce(fn) { |f, a| ["app", f, a] }

    # depth は根からここまでに通過した束縛の数。
    def map_vars(term, depth = 0, &visit)
      case term
      in ["var", i] then visit.call(i, depth)
      in ["mdata", data, body]
        ["mdata", data, map_vars(body, depth, &visit)]
      in ["proj", name, i, value]
        proj(name, i, map_vars(value, depth, &visit))
      in ["app", f, a]
        app(map_vars(f, depth, &visit), map_vars(a, depth, &visit))
      in ["lam" | "pi" => tag, a, b]
        [tag, map_vars(a, depth, &visit), map_vars(b, depth + 1, &visit)]
      in ["let", a, v, b]
        bind(map_vars(a, depth, &visit), map_vars(v, depth, &visit),
             map_vars(b, depth + 1, &visit))
      else term
      end
    end

    def shift(term, amount)
      map_vars(term) { |i, depth| var(i < depth ? i : i + amount) }
    end

    # 一番内側の束縛を一つ取り除く。外側の変数は一段近くなる。
    def substitute(body, value)
      map_vars(body) do |i, depth|
        if i < depth
          var(i)
        elsif i == depth
          shift(value, depth)
        else
          var(i - 1)
        end
      end
    end
  end
end
