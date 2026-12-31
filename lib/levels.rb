# frozen_string_literal: true

require_relative "names"

module MiniLean
  # 宇宙レベルを基底と加算分に分けて、公式カーネルの順序で正規化する。
  module Levels
    module_function

    # 同名の宇宙変数を別々に作る場合だけ使う。通常は :u で十分。
    Parameter = Data.define(:name) do
      def initialize(name:)
        raise ArgumentError, "expected a Symbol" unless name.is_a?(Symbol)
        super
      end
    end

    def parameter_name(level)
      level.is_a?(Parameter) ? level.name : level
    end

    def match_parameters?(arguments, names)
      arguments.length == names.length &&
        names.each_index.all? { |i| parameter_name(arguments[i]) == names[i] }
    end

    def succ(u) = u.is_a?(Integer) ? u + 1 : [:succ, u]
    def imax(u, v)
      return make_max(u, v) if positive?(v)
      simplify_imax(u, v)
    end

    def simplify_imax(u, v)
      return v if v == 0 || u == 0 || u == 1 || u == [:succ, 0]
      return u if same_tree?(u, v)
      [:imax, u, v]
    end

    # 子を左から先に処理し、親の計算に使う。共有された部分は一度だけ訪れる。
    def each_level(root)
      seen = {}.compare_by_identity
      stack = [root]
      until stack.empty?
        level = stack.last
        if seen.key?(level)
          stack.pop
          next
        end
        case level
        in [:succ, a]
          stack << a unless seen.key?(a)
        in [:max | :imax, a, b]
          stack << b unless seen.key?(b)
          stack << a unless seen.key?(a)
        in [:mvar, String | Symbol] | Symbol | Parameter
          # 変数名は子のレベルではない。
        in Integer if level >= 0
          # 数値は葉。
        else raise Error, "invalid universe #{level.inspect}"
        end
        next unless stack.last.equal?(level)

        yield level
        seen[level] = true
        stack.pop
      end
    end

    def params(level)
      return [] if level.is_a?(Integer) && level >= 0
      return [level] if level.is_a?(Symbol)
      return [level.name] if level.is_a?(Parameter)

      names = []
      each_level(level) do |part|
        name = parameter_name(part)
        names << name if name.is_a?(Symbol)
      end
      names
    end

    # 未解決の宇宙レベルはパラメータとは別物。宣言への登録時に検出する。
    def has_mvar?(level)
      return false unless level.is_a?(Array)
      each_level(level) do |part|
        return true if part.is_a?(Array) && part.first == :mvar
      end
      false
    end

    # level.h の has_param / is_not_zero / is_one を Ruby の level 表現で公開する。
    # 明示数は Integer に畳むが、手で作られた succ zero も同じ一として扱う。
    def has_param?(level) = !params(level).empty?
    def is_not_zero?(level) = positive?(level)
    def is_one?(level)
      level == 1 || (level.is_a?(Array) && level.length == 2 && level[0] == :succ && level[1] == 0)
    end

    # C++ の update_* は子が同じオブジェクトなら元の節を返す。
    # 変更があった場合は公式の mk_* と同じ簡約付き constructor を使う。
    def update_succ(level, new_child)
      raise Error, "expected a successor universe" unless level.is_a?(Array) && level.first == :succ
      return level if level[1].equal?(new_child)

      succ(new_child)
    end

    def update_max(level, new_left, new_right)
      unless level.is_a?(Array) && %i[max imax].include?(level.first)
        raise Error, "expected max or imax universe"
      end
      return level if level[1].equal?(new_left) && level[2].equal?(new_right)

      level.first == :max ? make_max(new_left, new_right) : imax(new_left, new_right)
    end

    # C++ is_geq(l1, l2) は l1 >= l2。leq? は左 <= 右なので引数順を反転する。
    def is_geq?(left, right) = leq?(right, left)

    # 公式 is_geq_core は正規化済み入力を前提にする。呼び出し側が守れる
    # よう別 API として残し、入力を正規化する is_geq? と混同しない。
    def is_geq_core?(normalized_left, normalized_right)
      leq?(normalized_right, normalized_left)
    end

    def lparams_to_levels(parameters)
      parameters.map { |name| parameter_name(name) }
    end

    # level.h の for_each は preorder で callback を呼び、false の枝は掘らない。
    # 同じ子が二度現れる DAG でも公式どおり各出現を訪ねる。
    def for_each_level(root)
      pending = [root]
      until pending.empty?
        level = pending.pop
        next unless yield level

        case level
        in [:succ, child]
          pending << child
        in [:max | :imax, left, right]
          pending << right << left
        in Symbol | Parameter | [:mvar, String | Symbol]
          # 葉
        in Integer if level >= 0
          # 葉
        else raise Error, "invalid universe #{level.inspect}"
        end
      end
      nil
    end

    # replace(level, f) と同じ preorder の置換。置換した節の子には入らず、
    # 変更された祖先だけ update_succ / update_max 相当で再構築する。
    def replace_level_with(root, &replacement)
      results = []
      stack = [[root, false]]
      until stack.empty?
        level, ready = stack.pop
        if ready
          results << case level
                     in [:succ, child] then update_succ(level, results.pop)
                     in [:max | :imax, left, right]
                       right_result = results.pop
                       left_result = results.pop
                       update_max(level, left_result, right_result)
                     else level
                     end
        else
          value = replacement.call(level)
          if !value.nil?
            results << value
            next
          end
          case level
          in [:succ, child]
            stack << [level, true] << [child, false]
          in [:max | :imax, left, right]
            stack << [level, true] << [right, false] << [left, false]
          else
            results << level
          end
        end
      end
      results.fetch(0)
    end

    # C++ level::to_offset は先頭の successor だけを取り除く。
    # `offset` は既存の Ruby API 名としてこの pair を返す。
    def offset(level)
      n = 0
      while level.is_a?(Array) && level.first == :succ
        n += 1
        level = level.last
      end
      level.is_a?(Integer) ? [0, n + level] : [level, n]
    end

    # 許可リストにない parameter のうち、raw tree で最初に現れる名前を返す。
    # nil は許可リストを指定しない呼び出しで、形式だけを検査する。
    def get_undef_param(level, allowed_params)
      allowed = allowed_params&.map { |param| parameter_name(param) }
      pending = [level]
      seen = {}.compare_by_identity
      until pending.empty?
        current = pending.pop
        next if seen.key?(current)
        seen[current] = true

        case current
        in Symbol
          name = parameter_name(current)
          return name if allowed && !allowed.include?(name)
        in Parameter
          raise Error, "invalid universe #{current.inspect}" unless current.name.is_a?(Symbol)
          return current.name if allowed && !allowed.include?(current.name)
        in [:succ, child]
          pending << child
        in [:max | :imax, left, right]
          pending << right << left
        in [:mvar, String | Symbol]
          # MVar は universe parameter ではない。
        in Integer if current >= 0
          # explicit level は universe parameter ではない。
        else
          raise Error, "invalid universe #{current.inspect}"
        end
      end
      nil
    end

    # Explicit level は zero から successor だけを重ねた形。
    def is_explicit?(level)
      while level.is_a?(Array) && level.first == :succ
        level = level[1]
      end
      level.is_a?(Integer) && level >= 0
    end

    # level.cpp の normalizes_to_zero は max の両枝と imax の右枝を見る。
    def normalizes_to_zero?(level) = zero?(level)

    # level.cpp の get_depth。explicit numeral は successor の段数を深さとする。
    def depth(level)
      return level if level.is_a?(Integer)
      return 0 unless level.is_a?(Array)

      memo = {}.compare_by_identity
      stack = [[level, false]]
      until stack.empty?
        node, ready = stack.pop
        next if memo.key?(node)
        case node
        in [:succ, child]
          if ready
            memo[node] = memo.fetch(child) + 1
          else
            stack << [node, true] << [child, false]
          end
        in [:max | :imax, left, right]
          if ready
            memo[node] = [memo.fetch(left), memo.fetch(right)].max + 1
          else
            stack << [node, true] << [right, false] << [left, false]
          end
        else
          memo[node] = 0
        end
      end
      memo.fetch(level)
    end

    LEVEL_KIND_RANK = { 0 => 0, :succ => 1, :max => 2, :imax => 3, :param => 4, :mvar => 5 }.freeze

    def level_kind_rank(level)
      return level.zero? ? 0 : 1 if level.is_a?(Integer)
      return 4 if level.is_a?(Symbol) || level.is_a?(Parameter)
      return LEVEL_KIND_RANK.fetch(level.first) if level.is_a?(Array)

      raise Error, "invalid universe #{level.inspect}"
    end

    # level.cpp の全順序。子へ進むたびに深さ、kind、hash の検査を繰り返す。
    def is_lt?(left, right, use_hash: true)
      pending = [[left, right]]
      until pending.empty?
        a, b = pending.pop
        next if same_tree?(a, b)
        depth_order = depth(a) <=> depth(b)
        return depth_order.negative? unless depth_order.zero?

        rank = level_kind_rank(a)
        rank_order = rank <=> level_kind_rank(b)
        return rank_order.negative? unless rank_order.zero?

        if use_hash
          require_relative "expr_hash" unless MiniLean.const_defined?(:ExprHash, false)
          hash_order = ExprHash.compute_level(a) <=> ExprHash.compute_level(b)
          return hash_order.negative? unless hash_order.zero?
        end

        case rank
        when 0
          return false
        when 1
          pending << [a.is_a?(Integer) ? a - 1 : a[1], b.is_a?(Integer) ? b - 1 : b[1]]
        when 2, 3
          pending << [a[2], b[2]] << [a[1], b[1]]
        when 4
          return compare_names(parameter_name(a), parameter_name(b)).negative?
        when 5
          return compare_names(a[1].to_s, b[1].to_s).negative?
        end
      end
      false
    end

    def plus(level, amount)
      return level + amount if level.is_a?(Integer)
      amount.times { level = [:succ, level] }
      level
    end

    def maximum?(a) = a.is_a?(Array) && a.first == :max
    def imax?(a) = a.is_a?(Array) && a.first == :imax

    # パラメータは 0 にも正にもなり得るので、この二つは互いの否定ではない。
    def positive?(root)
      any_level_leaf?(root) do |leaf|
        next leaf.positive? if leaf.is_a?(Integer)
        leaf.is_a?(Array) && leaf.first == :succ
      end
    end

    def zero?(root)
      !any_level_leaf?(root) { |leaf| leaf != 0 }
    end

    # max は両辺、imax は右辺だけでゼロかどうかが決まる。succ の中には入らない。
    def any_level_leaf?(root)
      return yield(root) unless maximum?(root) || imax?(root)

      seen = {}.compare_by_identity
      stack = [root]
      until stack.empty?
        level = stack.pop
        next if seen.key?(level)
        seen[level] = true
        if maximum?(level)
          stack.push(level[2], level[1])
        elsif imax?(level)
          stack << level[2]
        elsif yield(level)
          return true
        end
      end
      false
    end

    # max(x, x) = x なので、共有された枝は最初の一回だけ展開する。
    def components(root)
      return [root] unless maximum?(root)

      parts = []
      seen = {}.compare_by_identity
      stack = [root]
      until stack.empty?
        level = stack.pop
        next if seen.key?(level)

        seen[level] = true
        if maximum?(level)
          stack.push(level[2], level[1])
        else
          parts << level
        end
      end
      parts
    end

    def kind_rank(base)
      case base
      in 0 then 0
      in [:max, _, _] then 2
      in [:imax, _, _] then 3
      in Symbol | Parameter then 4
      in [:mvar, _] then 5
      end
    end

    # Lean Level API の正規化順序キー。normal はこれを使わず、kernel の is_norm_lt 順序を使う。
    # 再帰を避けるため、種類は右から、値は左から読む二つの配列に分ける。
    def name_order_key(name)
      parts = Names.components(name)
      kinds = parts.reverse_each.map { |part| part.is_a?(Integer) ? 0 : 1 }
      [kinds, parts]
    end

    SIMPLE_NAME = /\A[a-zA-Z_][a-zA-Z_0-9]*\z/

    def compare_names(left, right)
      return 0 if left == right

      a, b = left.to_s, right.to_s
      # よく使う単純な変数名には分解が要らない。
      # Ruby の入力では同じ綴りの String と Symbol も異なるメタ変数になり得る。
      return left.class.name <=> right.class.name if a == b
      return a <=> b if SIMPLE_NAME.match?(a) && SIMPLE_NAME.match?(b)

      order = Names.lexical_key(Names.components(a)) <=> Names.lexical_key(Names.components(b))
      order.zero? ? a <=> b : order
    end

    # 公式の is_norm_lt と同じく、外側の加算分は左右の子が一致した後に比べる。
    def compare_levels(left, right)
      stack = [[left, right]]
      seen = {}
      until stack.empty?
        a, b = stack.pop
        next if a.equal?(b)
        x, i = offset(a)
        y, j = offset(b)
        rank = kind_rank(x)
        difference = rank <=> kind_rank(y)
        return difference unless difference.zero?

        if maximum?(x) || imax?(x)
          stack << [i, j] unless i == j
          pair = [x.object_id, y.object_id]
          next if seen[pair]
          seen[pair] = true
          stack << [x[2], y[2]] << [x[1], y[1]]
        else
          x, y = x[1], y[1] if rank == 5
          name_order = compare_names(parameter_name(x), parameter_name(y))
          return name_order unless name_order.zero?
          return i <=> j unless i == j
        end
      end
      0
    end

    # max は同じ基底ごとに最大の加算分を残し、外側の succ を各項に配る。
    def normalize_max(parts, extra)
      sorted = parts.flat_map { |part| components(part) }
      sorted.sort! { |a, b| compare_levels(a, b) }
      amounts = []
      sorted.each do |term|
        base, k = offset(term)
        if !amounts.empty? && same_tree?(amounts.last.first, base)
          amounts.last[1] = k
        else
          amounts << [base, k]
        end
      end
      first, number = amounts.first
      if first == 0 && amounts.any? { |base, k| base != 0 && k >= number }
        amounts.shift
      end
      terms = amounts.map { |base, k| plus(base, k + extra) }
      # 公式の mk_max(buffer) は末尾の二項から始めて右結合で組み立てる。
      terms.reverse_each.reduce { |right, left| make_max(left, right) }
    end

    # imax から生じる max はその場で構築する。再度の並べ替えは行わない。
    def make_max(a, b)
      # 等しい二つの節では左を残す。次の宇宙代入では節の同一性も使う。
      return a if same_tree?(a, b)
      return b if a == 0 || max_contains?(b, a)
      return a if b == 0 || max_contains?(a, b)
      x, i = offset(a)
      y, j = offset(b)
      same_tree?(x, y) ? (i > j ? a : b) : [:max, a, b]
    end

    def max_contains?(level, part)
      maximum?(level) && (same_tree?(level[1], part) || same_tree?(level[2], part))
    end

    def normal(root, results = nil)
      return root unless root.is_a?(Array)

      results ||= {}.compare_by_identity
      return results[root] if results.key?(root)
      stack = [[root, nil]]
      until stack.empty?
        level, children = stack.pop
        next if results.key?(level)
        base, k = offset(level)
        unless maximum?(base) || imax?(base)
          results[level] = plus(base, k)
          next
        end

        # 初回は子の計算を予約し、二回目にその結果を合成する。
        unless children
          children = maximum?(base) ? components(base) : base.drop(1)
          stack << [level, children]
          children.reverse_each { |child| stack << [child, nil] }
          next
        end

        parts = children.map { |child| results.fetch(child) }
        if maximum?(base)
          results[level] = normalize_max(parts, k)
        else
          a, b = parts
          # 正規形に imax が残るのは右辺の正値性が確定しない場合だけ。
          value = imax?(b) ? simplify_imax(a, b) : imax(a, b)
          # 子が変わらない imax は同じ節を返す。大小比較で子へ進むときに再利用できる。
          if imax?(value) && value[1].equal?(base[1]) && value[2].equal?(base[2])
            results[level] = level
          else
            results[level] = plus(value, k)
          end
        end
      end
      results.fetch(root)
    end

    # Array#== は深い配列でネイティブスタックを使い切るため、対応する節を一組ずつ比較する。
    def same_tree?(left, right)
      return true if left.equal?(right)
      unless left.is_a?(Array) && right.is_a?(Array)
        return parameter_name(left) == parameter_name(right)
      end

      seen = {}
      stack = [[left, right]]
      until stack.empty?
        a, b = stack.pop
        next if a.equal?(b)
        unless a.is_a?(Array) && b.is_a?(Array)
          return false unless parameter_name(a) == parameter_name(b)
          next
        end
        return false unless a.length == b.length
        pair = [a.object_id, b.object_id]
        next if seen[pair]
        seen[pair] = true
        # 定数の宇宙引数列では、先頭もタグではなく比較対象の変数。
        (a.length - 1).downto(0) { |i| stack << [a[i], b[i]] }
      end
      true
    end

    # C++ level::is_equivalent calls check_system("level constraints") before
    # comparing. That overload checks stack/memory, not heartbeat/cancellation.
    def equal?(a, b, budget: nil)
      budget&.check_memory_only
      same_tree?(a, b) || same_tree?(normal(a), normal(b))
    end

    def leq?(left, right)
      normalized = {}.compare_by_identity
      pending = [[:compare, left, right]]
      answer = false
      until pending.empty?
        action, left, right = pending.pop
        # 直前の答えだけで決まる枝は調べない。&& と || の短絡評価に対応する。
        next if action == :and && !answer
        next if action == :or && answer
        if action == :split_imax
          pending << [:and, left[2], right] << [:compare, left[1], right] unless answer
          next
        end

        a = normal(left, normalized)
        b = normal(right, normalized)
        if a == 0 || same_tree?(a, b)
          answer = true
        elsif maximum?(a)
          pending << [:and, a[2], b] << [:compare, a[1], b]
        elsif maximum?(b)
          # 両方の候補で失敗しても、左の imax を分ければ証明できることがある。
          pending << [:split_imax, a, b] if imax?(a)
          pending << [:or, a, b[2]] << [:compare, a, b[1]]
        elsif imax?(a)
          pending << [:and, a[2], b] << [:compare, a[1], b]
        elsif imax?(b)
          pending << [:compare, a, b[2]]
        else
          x, i = offset(a)
          y, j = offset(b)
          if x == 0 || same_tree?(x, y)
            answer = i <= j
          elsif i == j && i.positive?
            pending << [:compare, x, y]
          else
            answer = false
          end
        end
      end
      answer
    end

    def replace(tree, mapping, memo = {}.compare_by_identity)
      return tree if mapping.empty?
      return tree unless tree.is_a?(Array)
      return memo[tree] if memo.key?(tree)

      # 宇宙変数は束縛の深さによらない。別の位置から参照された式も一度で済む。
      stack = [tree]
      until stack.empty?
        term = stack.last
        if memo.key?(term)
          stack.pop
          next
        end

        case term
        in ["sort", level]
          memo[term] = ["sort", replace_level(level, mapping)]
        in ["const", name, levels]
          memo[term] = ["const", name, levels.map { |u| replace_level(u, mapping) }]
        else
          # 注釈のデータは式ではないので本体だけを訪れる。
          children = term.first == "mdata" ? [term[2]] : term
          children.reverse_each do |child|
            stack << child if child.is_a?(Array) && !memo.key?(child)
          end
          next unless stack.last.equal?(term)

          memo[term] = if term.first == "mdata"
                         ["mdata", term[1], memo.fetch(term[2])]
                       else
                         term.map { |child| memo.fetch(child, child) }
                       end
        end
        stack.pop
      end
      memo.fetch(tree)
    end

    # 宣言をまたぐ同名の変数は、Ruby の Symbol が同一でも別の束縛に属する。
    # この印は置換表だけに置き、結果の式には残さない。
    FreshParameter = Data.define(:name)

    def substitution(params, arguments, scope)
      params.zip(arguments).to_h do |name, value|
        fresh = name.equal?(value) && scope&.include?(name)
        [name, fresh ? FreshParameter.new(name) : value]
      end
    end

    def replace_level(level, mapping)
      unless level.is_a?(Array)
        value = mapping.fetch(parameter_name(level), level)
        return value.is_a?(FreshParameter) ? value.name : value
      end

      # Lean の update_max と同様、子が変わった節だけを作り直す。
      # 同じ :u を代入するだけで max u 0 が u に縮むのを防ぐ。
      changed = {}.compare_by_identity
      each_level(level) do |part|
        if part.is_a?(Symbol) || part.is_a?(Parameter)
          replacement = mapping.fetch(parameter_name(part), part)
          next if replacement.equal?(part)
          changed[part] = replacement.is_a?(FreshParameter) ? replacement.name : replacement
          next
        end
        next unless part.is_a?(Array) && part.first != :mvar
        op, left, right = part
        next unless changed.key?(left) || changed.key?(right)

        a = changed.fetch(left, left)
        b = changed.fetch(right, right)
        changed[part] = case op
                        when :succ then succ(a)
                        when :max then make_max(a, b)
                        when :imax then imax(a, b)
                        end
      end
      changed.fetch(level, level)
    end
  end
end
