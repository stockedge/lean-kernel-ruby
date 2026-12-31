# frozen_string_literal: true

require_relative "diagnostics"
require_relative "names"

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
        parts = alpha_parts(term)
        parts.map { |child| structure(child, memo) }
      end
    end

    def self.binder_name?(name)
      name.is_a?(String) || name.is_a?(Names::StructuredName)
    end

    # String は Name の既存表示形式として読む。数値成分、引用されたドット、
    # 匿名名の区別を保ち、binder name 以外の文字列には適用しない。
    def self.canonical_binder_name(name)
      return name unless binder_name?(name)
      return name if name.is_a?(Names::StructuredName)

      parts = Names.components(name).map do |part|
        [part.is_a?(Integer) ? :num : :str, part]
      end
      canonical = Names::StructuredName.from_components(parts)
      return canonical if canonical.to_s == name
      # Export.lean quotes this literal component so it cannot be confused with
      # the reserved display name for Name.anonymous.
      return canonical if name == "«[anonymous]»" && parts == [[:str, "[anonymous]"]]

      name
    end

    # Index と構文表示で同じ束縛メタデータ正規化を使う。
    def self.alpha_parts(parts)
      case parts
      in ["lam" | "pi", _, _, name, info] if binder_name?(name) && BINDER_INFO.include?(info)
        parts.take(3)
      in ["let", _, _, _, name] if binder_name?(name)
        parts.take(4)
      in ["let", _, _, _, name, true] if binder_name?(name)
        [*parts.take(4), "_", true]
      in ["let", _, _, _, name, false] if binder_name?(name)
        parts.take(4)
      else parts
      end
    end

    # 省略された既定値を、Lean Expr が持つ同じフィールド値へそろえる。
    # 文字列の "_" は通常の名前なので anonymous と同一視しない。
    def self.strict_parts(parts)
      case parts
      in ["lam" | "pi", _, _, name, info] if binder_name?(name) && BINDER_INFO.include?(info)
        canonical = canonical_binder_name(name)
        canonical == Names::StructuredName.anonymous && info == "default" ? parts.take(3) :
          [*parts.take(3), canonical, info]
      in ["let", type, value, body]
        ["let", type, value, body, Names::StructuredName.anonymous, false]
      in ["let", type, value, body, name] if binder_name?(name)
        ["let", type, value, body, canonical_binder_name(name), false]
      in ["let", _, _, _, name, nondep] if binder_name?(name) && (nondep == true || nondep == false)
        [*parts.take(4), canonical_binder_name(name), nondep]
      else parts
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
      [tag, domain, body, name.nil? ? Names::StructuredName.anonymous : name, info.to_s]
    end

    def bind(type, value, body, name: nil, nondep: false)
      term = ["let", type, value, body]
      return [*term, name.nil? ? Names::StructuredName.anonymous : name, true] if nondep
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

    # Replaces bvar 0, bvar 1, ... with the substitutions in that order.
    # A substitution is lifted by the number of binders around its occurrence.
    def instantiate(term, substitutions)
      instantiate_range(term, 0, substitutions.length, substitutions)
    end

    # As in Lean.Expr.instantiateRev, the first substitution replaces the
    # outermost loose variable and the last replaces bvar 0.
    def instantiate_rev(term, substitutions)
      instantiate_rev_range(term, 0, substitutions.length, substitutions)
    end

    def instantiate_range(term, begin_index, end_index, substitutions)
      instantiate_substitution_range(term, begin_index, end_index, substitutions, reverse: false)
    end

    def instantiate_rev_range(term, begin_index, end_index, substitutions)
      instantiate_substitution_range(term, begin_index, end_index, substitutions, reverse: true)
    end

    # `variables` is ordered from the outermost to the innermost abstracted
    # variable. Metavariables follow the same identity rule as free variables.
    def abstract(term, variables)
      abstract_range(term, variables.length, variables)
    end

    def abstract_range(term, count, variables)
      unless count.is_a?(Integer) && count >= 0 && variables.is_a?(Array)
        raise ArgumentError, "abstract range must be a natural number and an Array"
      end

      selected = variables.take([count, variables.length].min)
      rewrite_atoms(term, 0, {}) do |atom, depth|
        next atom unless atom.is_a?(Array) && %w[fvar mvar].include?(atom.first)

        index = selected.rindex { |candidate| candidate.is_a?(Array) && candidate.first == atom.first && candidate[1] == atom[1] }
        index ? var(depth + selected.length - index - 1) : atom
      end
    end

    # Lean.Expr.replace: return nil to descend into a node; return an Expr to
    # replace it and prune that node's children.
    def replace_expr(root, &replace)
      raise ArgumentError, "replace_expr requires a block" unless replace

      cache = {}.compare_by_identity
      stack = [[root, false]]
      until stack.empty?
        term, rebuild = stack.pop
        next if cache.key?(term)

        unless rebuild
          replacement = replace.call(term)
          if replacement
            cache[term] = replacement
            next
          end
          children = VARIABLE_CHILDREN[term.first]
          unless children
            cache[term] = term
            next
          end
          stack << [term, true]
          children.reverse_each { |index, _increment| stack << [term[index], false] }
          next
        end

        child_values = VARIABLE_CHILDREN.fetch(term.first).map { |index, _increment| cache.fetch(term[index]) }
        changed = child_values.each_with_index.any? { |child, i| !child.equal?(term[VARIABLE_CHILDREN.fetch(term.first)[i][0]]) }
        unless changed
          cache[term] = term
          next
        end
        copy = term.dup
        VARIABLE_CHILDREN.fetch(term.first).each_with_index { |(index, _increment), i| copy[index] = child_values[i] }
        cache[term] = copy
      end
      cache.fetch(root)
    end

    # Lean's for_each callback returns true to visit children, false to prune
    # them. Applications optionally include all partial application nodes.
    def for_each_expr(root, with_offset: true, partial_apps: true)
      raise ArgumentError, "for_each_expr requires a block" unless block_given?

      seen = {}.compare_by_identity
      stack = [[root, 0, :node]]
      until stack.empty?
        term, depth, mode = stack.pop
        if mode == :function
          if term.first == "app"
            stack << [term[2], depth, :node]
            stack << [term[1], depth, :function]
          else
            stack << [term, depth, :node]
          end
          next
        end

        atomic = %w[const var sort].include?(term.first)
        layer = with_offset ? (seen[depth] ||= {}.compare_by_identity) : seen
        next if !atomic && layer.key?(term)
        layer[term] = true unless atomic
        should_visit = with_offset ? yield(term, depth) : yield(term)
        next unless should_visit

        case term.first
        when "mdata", "proj"
          stack << [term[term.first == "mdata" ? 2 : 3], depth, :node]
        when "app"
          stack << [term[2], depth, :node]
          stack << [term[1], depth, partial_apps ? :node : :function]
        when "lam", "pi"
          stack << [term[2], depth + 1, :node]
          stack << [term[1], depth, :node]
        when "let"
          stack << [term[3], depth + 1, :node]
          stack << [term[2], depth, :node]
          stack << [term[1], depth, :node]
        end
      end
      nil
    end

    def find_expr(root, &predicate)
      raise ArgumentError, "find_expr requires a block" unless predicate

      found = nil
      for_each_expr(root, with_offset: false) do |term|
        next false if found
        if predicate.call(term)
          found = term
          false
        else
          true
        end
      end
      found
    end

    # The callback returns :found, :visit, or :done. Partial application nodes
    # are deliberately omitted, as in Lean.Expr.findExt?.
    def find_ext_expr(root, &step)
      raise ArgumentError, "find_ext_expr requires a block" unless step

      found = nil
      for_each_expr(root, with_offset: false, partial_apps: false) do |term|
        next false if found
        case step.call(term)
        when :found
          found = term
          false
        when :visit then true
        when :done then false
        else raise ArgumentError, "find_ext_expr block must return :found, :visit, or :done"
        end
      end
      found
    end

    private

    def instantiate_substitution_range(term, begin_index, end_index, substitutions, reverse:)
      unless substitutions.is_a?(Array) && begin_index.is_a?(Integer) && end_index.is_a?(Integer) &&
             begin_index >= 0 && begin_index <= end_index && end_index <= substitutions.length
        raise ArgumentError, "instantiate range must satisfy 0 <= begin <= end <= substitutions.length"
      end
      count = end_index - begin_index
      return term if count.zero?

      selected = substitutions[begin_index...end_index]
      map_vars(term, 0, { skip_bound: true }) do |index, depth|
        if index < depth
          var(index)
        elsif index < depth + count
          position = index - depth
          position = count - position - 1 if reverse
          shift(selected.fetch(position), depth)
        else
          var(index - count)
        end
      end
    end
  end
end
