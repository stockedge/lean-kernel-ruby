# frozen_string_literal: true

require_relative "term_index"
require_relative "terms"

module MiniLean
  class ComparisonCache
    include Terms

    def initialize
      @index = TermIndex.new
      @alpha_index = TermIndex.new(ignore_binder_names: true, summarize_free_indices: true)
      @parents = {}
      @nearest = {}
      @shifted_ids = {}
      @types = {}
      @known = {}
      @heads = {}
      @core_heads = {}
      @unfolded = {}
      @active_heads = {}
      @success = {}
      @failed_arguments = {}
      @branch_depth = 0
    end

    def extend_context(context, entry)
      child = [entry, *context]
      @parents[@index.scope(child)] = @index.scope(context)
      child
    end

    def inferred_type(term, context)
      lookup_type(@types, term, context) { yield }
    end

    def cached_type(term, context, infer_only: false)
      cache = infer_only ? @known : @types
      lookup_type(cache, term, context)
    end

    # 再帰をループに置き換えたときも、途中で確定した型を同じ表に残す。
    def remember_type(term, context, type, infer_only: false)
      cache = infer_only ? @known : @types
      lookup_type(cache, term, context) { type }
    end

    # 束縛名を無視しても、外側の変数を参照する範囲は変わらない。
    # 簡約用の索引で既に閉じていると分かる let の本体は、代入時に走査しない。
    def closed_at?(term, depth)
      @index.closed_at?(term, depth) || @alpha_index.closed_at?(term, depth)
    end

    def remember_closed(term, depth) = @index.remember_closed(term, depth)
    def loose_variable?(term, depth) = @index.loose_variable?(term, depth)
    def has_local?(term, context) = @index.has_local?(term, context.size)

    def known_type(term, context)
      # 深い証明の推論では、閉じた式ごとに補助メソッドのフレームを残さない。
      return @known[@alpha_index.id(term)] ||= yield unless @index.loose_variable?(term, 0)
      lookup_type(@known, term, context) { yield }
    end

    # 定数には局所変数がない。定数名と宇宙引数の組で展開結果が決まる。
    def unfolded_body(constant)
      @unfolded[@index.id(constant)] ||= yield
    end

    # δ 簡約の手前まで進めた結果だけを保存する。
    # 既存の第3位置引数 `cheap_proj` はそのまま受け取る。
    # 再帰子用の指定はキーワード引数にし、古い呼び出し方との意味を保つ。
    def core_head(term, context, cheap_proj = false, cheap_rec: false)
      key, skip = term_key(term, context)
      return shift(@core_heads[key], skip) if @core_heads.key?(key)
      # 連続する let をたどる間は、ブロックなしで既存の結果だけを探す。
      return unless block_given?
      # 射影の対象を展開せずに止まった結果は、通常の簡約に流用できない。
      result = yield
      @core_heads[key] = shift(result, -skip) unless cheap_rec || cheap_proj
      result
    end

    # 深い再帰では親の呼び出し位置を残し、別の Ruby スタックで子を解く。
    HEAD_BATCH = 4

    def reduced_head(term, context)
      key, skip = term_key(term, context)
      return shift(@heads[key], skip) if @heads.key?(key)
      result = with_head_frame(key) { yield }
      @heads[key] = shift(result, -skip)
      result
    end

    def core_frame(term, context, cheap_rec: false, cheap_proj: false, &compute)
      key, = term_key(term, context)
      with_head_frame([:core, key, cheap_rec, cheap_proj], &compute)
    end

    private def with_head_frame(key)
      raise DepthExceeded, "cyclic head reduction" if @active_heads.key?(key)

      depth = @active_heads.size
      @active_heads[key] = true
      begin
        # 同じスレッドで実行するので、予算も局所文脈も親から引き継ぐ。
        split = depth.positive? && (depth % HEAD_BATCH).zero?
        split ? Fiber.new { yield }.resume : yield
      ensure
        @active_heads.delete(key)
      end
    end

    # 別々に構築した共有グラフでも、同じ形なら根の番号が一致する。
    def syntax_id(term) = @index.id(term)

    def same_syntax?(left, right)
      left.equal?(right) || @index.id(left) == @index.id(right)
    end

    # Lean.Expr.equal と Lean.Expr.eqv の名前で既存索引を使えるようにする。
    def expr_equal?(left, right) = same_syntax?(left, right)

    # 公式の式の等価比較は、入れ子の束縛についても表示名と暗黙指定を無視する。
    def alpha_equal?(left, right)
      left.equal?(right) || @alpha_index.id(left) == @alpha_index.id(right)
    end

    def expr_eqv?(left, right) = alpha_equal?(left, right)

    def known_equal?(left, right, context)
      alpha_equal?(left, right) || @success.key?(pair(left, right, context))
    end

    def remember_equal(left, right, context)
      @success[pair(left, right, context)] = true
    end

    def equivalent?(left, right, context)
      return true if alpha_equal?(left, right)
      key = pair(left, right, context)
      return true if @success[key]
      return false unless yield

      @success[key] = true
    end

    def arguments_match?(left, right, context)
      key = pair(left, right, context)
      return false if @failed_arguments[key]
      return true if with_comparison_branch { yield }

      @failed_arguments[key] = true
      false
    end

    # 引数や射影の比較に失敗したら、呼び出し元で別の簡約を試す。
    # その戻り先を残したまま、深い比較だけ Ruby のスタックを切り替える。
    BRANCH_BATCH = 16

    def with_comparison_branch
      depth = @branch_depth
      @branch_depth += 1
      split = depth.positive? && (depth % BRANCH_BATCH).zero?
      split ? Fiber.new { yield }.resume : yield
    ensure
      @branch_depth = depth
    end

    private

    FirstType = Data.define(:term, :context, :type)

    # 違う高さの式は変数番号をずらしても一致しない。各高さの最初の一件は
    # そのまま保存し、二件目の照会が来てから共通の文脈に移す。
    def lookup_type(cache, term, context)
      unless @index.loose_variable?(term, 0)
        key = @alpha_index.id(term)
        return cache[key] unless block_given?
        return cache[key] ||= yield
      end
      slot = [:height, @alpha_index.alpha_height(term)]
      first = cache[slot]
      unless first
        return unless block_given?
        type = yield
        # 推論中に同じ高さの別の式が登録された場合も、その結果を残す。
        unless cache.key?(slot)
          cache[slot] = FirstType.new(term, context, type)
          return type
        end
        first = cache[slot]
      end
      if first.is_a?(FirstType)
        if context.equal?(first.context) && alpha_equal?(term, first.term)
          return first.type
        end
        old_key, old_skip = term_key(first.term, first.context)
        cache[old_key] = shift(first.type, -old_skip)
        cache[slot] = :indexed
      end
      key, skip = term_key(term, context)
      return shift(cache[key], skip) if cache.key?(key)
      return unless block_given?

      type ||= yield
      cache[key] = shift(type, -skip)
      type
    end

    # 保存先のキーと、現在の文脈からそこまで戻る段数を返す。
    def term_key(term, context)
      id = @alpha_index.id(term)
      return [id, 0] unless @alpha_index.loose_variable?(term, 0)

      scope = @index.scope(context)
      skip = 0
      if @parents.key?(scope)
        # 最小の自由な変数番号は式だけで決まる。親をたどれる段数は文脈で変わる。
        nearest = @nearest[id] ||= nearest_local(term)
        while skip < nearest && @parents.key?(scope)
          scope = @parents[scope]
          skip += 1
        end
      end
      if skip.positive?
        # 同じ部分式を同じ段数だけ移すと変数番号も同じになる。
        # 式の番号だけを再利用し、変数が指す文脈は毎回区別する。
        id = @shifted_ids[[id, skip]] ||= @alpha_index.id(shift(term, -skip))
      end
      [[id, scope], skip]
    end

    def nearest_local(term)
      nearest = @alpha_index.nearest_free_index(term)
      return nearest unless nearest.nil?

      # Huge free indices use the exact old walk; the compact summary is
      # intentionally bounded and never allocates in proportion to an index.
      limit = Float::INFINITY
      map_vars(term) do |i, depth|
        return 0 if i == depth
        limit = [limit, i - depth].min if i > depth
        var(i)
      end
      limit
    end

    def pair(left, right, context)
      # 両辺が参照する最も近い束縛は異なることがある。各辺を別々に
      # 親の文脈へ戻す。判定結果は真偽値なので、戻った段数は保存しない。
      a, = term_key(left, context)
      b, = term_key(right, context)
      # 閉じた式は番号だけ、開いた式は [番号, 文脈]。左右の交換を許す。
      [Array(a), Array(b)].minmax
    end
  end
end
