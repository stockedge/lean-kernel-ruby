# frozen_string_literal: true

require_relative "diagnostics"

module MiniLean
  # JSON と同じ木。変数は名前に関係なく最も近い束縛を 0 と数える。
  module Terms
    def var(i) = ["var", i]
    def sort(u) = ["sort", u]
    def const(name, *levels) = ["const", name, levels]
    def nat(n) = ["nat", n]
    BINDER_INFO = %w[default implicit strictImplicit instImplicit].freeze

    # Lean.Expr.eqv 相当。binder name/info は無視し、metadata を含む構文は比較する。
    def self.expr_eqv?(left, right)
      return true if left.equal?(right)

      require_relative "term_index" unless MiniLean.const_defined?(:TermIndex, false)
      require_relative "expr_equality_heartbeat" unless MiniLean.const_defined?(:ExprEqualityHeartbeat, false)
      require_relative "resources" unless MiniLean.const_defined?(:Budget, false)
      Budget.add_heartbeats(ExprEqualityHeartbeat.count(left, right, compare_binder_info: false))
      index = TermIndex.new(ignore_binder_names: true)
      index.id(left) == index.id(right)
    end

    # Lean.Expr.equal 相当。binder name/info、let name/nondep、metadata を比較する。
    def self.expr_equal?(left, right)
      return true if left.equal?(right)

      require_relative "term_index" unless MiniLean.const_defined?(:TermIndex, false)
      require_relative "expr_equality_heartbeat" unless MiniLean.const_defined?(:ExprEqualityHeartbeat, false)
      require_relative "resources" unless MiniLean.const_defined?(:Budget, false)
      Budget.add_heartbeats(ExprEqualityHeartbeat.count(left, right, compare_binder_info: true))
      index = TermIndex.new
      index.id(left) == index.id(right)
    end

    # Lean.LBool parity: :false, :true, or :exhausted. The budget counts the
    # same structural work as Lean's budgeted_expr_eq_fn, including app spines
    # and metadata payloads. Shared pairs are memoized by object identity.
    def self.expr_equal_budgeted(left, right, budget)
      require_relative "resources" unless MiniLean.const_defined?(:Budget, false)
      require_relative "budgeted_expr_equality"
      BudgetedExprEquality.new(budget, compare_binder_info: true).compare(left, right)
    end

    def self.expr_eqv_budgeted(left, right, budget)
      require_relative "resources" unless MiniLean.const_defined?(:Budget, false)
      require_relative "budgeted_expr_equality"
      BudgetedExprEquality.new(budget, compare_binder_info: false).compare(left, right)
    end

    # 計算を行わずに式の構造を比べるときは、引数の表示名と暗黙指定を外す。
    def self.structure(term, memo = {}.compare_by_identity)
      return term unless term.is_a?(Array)
      # 注釈には式と同じ形のデータも入る。名前を除くのは本体だけ。
      if term in ["mdata", data, body]
        return memo[term] ||= ["mdata", data, structure(body, memo)]
      end
      memo[term] ||= begin
        parts = case term
                in ["lam" | "pi", _, _, String, String] then term.take(3)
                in ["let", _, _, _, String] then term.take(4)
                in ["let", _, _, _, String, true] then [*term.take(4), "_", true]
                else term
                end
        parts.map { |child| structure(child, memo) }
      end
    end

    def lam(domain, body, name: nil, info: :default)
      binding_term("lam", domain, body, name, info)
    end

    def pi(domain, body, name: nil, info: :default)
      binding_term("pi", domain, body, name, info)
    end

    private def binding_term(tag, domain, body, name, info)
      return [tag, domain, body] if name.nil? && info.to_s == "default"
      raise Error, "invalid binder info" unless BINDER_INFO.include?(info.to_s)
      [tag, domain, body, name || "_", info.to_s]
    end

    def bind(type, value, body, name: nil, nondep: false)
      term = ["let", type, value, body]
      return [*term, name || "_", true] if nondep
      term << name unless name.nil?
      term
    end
    def app(fn, *args) = args.reduce(fn) { |f, a| ["app", f, a] }

    # depth は根からここまでに通過した束縛の数。
    # 各組は [子の位置, その子に入るとき増える束縛の数]。
    VARIABLE_CHILDREN = {
      "mdata" => [[2, 0]], "proj" => [[3, 0]],
      "app" => [[1, 0], [2, 0]],
      "lam" => [[1, 0], [2, 1]], "pi" => [[1, 0], [2, 1]],
      "let" => [[1, 0], [2, 0], [3, 1]]
    }.freeze

    def map_vars(root, depth = 0, memo = {})
      rewrite_atoms(root, depth, memo) do |term, current|
        term.first == "var" ? yield(term[1], current) : term
      end
    end

    # 変数の代入と、局所変数を束縛する操作で同じ反復走査を使う。
    private def rewrite_atoms(root, depth, memo, replace: nil)
      stack = [[root, depth, false]]
      until stack.empty?
        term, current, rebuild = stack.pop
        # 同じノードでも、束縛の深さが違えば置換結果が違う。
        layer = memo[current] ||= {}.compare_by_identity
        next if layer.key?(term)

        children = VARIABLE_CHILDREN[term.first]
        if replace && !rebuild && (replacement = replace.call(term, current))
          layer[term] = replacement
        elsif memo[:skip_bound] && @comparisons&.closed_at?(term, current)
          layer[term] = term
        elsif !children
          result = yield term, current
          layer[term] = result == term ? term : result
        elsif rebuild
          layer[term] = rebuild_children(term, children, current, memo)
          # 非ゼロの shift が何も変えなければ、外側の変数を参照していない。
          # 同じ変数を代入する場合にも式は変わらないので、通常の代入では記録しない。
          if memo[:shifting] && layer[term].equal?(term)
            @comparisons&.remember_closed(term, current)
          end
        else
          stack << [term, current, true]
          children.reverse_each do |index, increment|
            stack << [term[index], current + increment, false]
          end
        end
      end
      memo.fetch(depth).fetch(root)
    end

    private def rebuild_children(term, children, depth, memo)
      copy = nil
      children.each do |index, increment|
        child = memo.fetch(depth + increment).fetch(term[index])
        next if child.equal?(term[index])
        copy ||= term.dup
        copy[index] = child
      end
      copy || term
    end

    def shift(term, amount)
      return term if amount.zero?
      map_vars(term, 0, { skip_bound: true, shifting: true }) do |i, depth|
        var(i < depth ? i : i + amount)
      end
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
