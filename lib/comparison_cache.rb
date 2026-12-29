# frozen_string_literal: true

require_relative "term_index"

module MiniLean
  class ComparisonCache
    def initialize
      @index = TermIndex.new
      @types = {}
      @known = {}
      @heads = {}
      @core_heads = {}
      @unfolded = {}
      @active_heads = {}
      @success = {}
      @failed_arguments = {}
    end

    # 同じ項でも var(0) の意味は束縛ごとに変わる。成功した推論だけを保存する。
    def inferred_type(term, context)
      @types[term_key(term, context)] ||= yield
    end

    def cached_type(term, context, infer_only: false)
      cache = infer_only ? @known : @types
      cache[term_key(term, context)]
    end

    # 再帰をループに置き換えたときも、途中で確定した型を同じ表に残す。
    def remember_type(term, context, type, infer_only: false)
      cache = infer_only ? @known : @types
      cache[term_key(term, context)] ||= type
    end

    def closed_at?(term, depth) = @index.closed_at?(term, depth)
    def remember_closed(term, depth) = @index.remember_closed(term, depth)
    def loose_variable?(term, depth) = @index.loose_variable?(term, depth)
    def has_local?(term) = @index.has_local?(term)

    def known_type(term, context)
      @known[term_key(term, context)] ||= yield
    end

    # 定数には局所変数がない。定数名と宇宙引数の組で展開結果が決まる。
    def unfolded_body(constant)
      @unfolded[@index.id(constant)] ||= yield
    end

    # δ 簡約の手前まで進めた結果だけを保存する。
    def core_head(term, context, cheap_proj)
      key = term_key(term, context)
      return @core_heads[key] if @core_heads.key?(key)
      # 射影の対象を展開せずに止まった結果は、通常の簡約に流用できない。
      result = yield
      @core_heads[key] = result unless cheap_proj
      result
    end

    # 深い再帰では親の呼び出し位置を残し、別の Ruby スタックで子を解く。
    HEAD_BATCH = 6

    def reduced_head(term, context)
      key = term_key(term, context)
      return @heads[key] if @heads.key?(key)
      @heads[key] = with_head_frame(key) { yield }
    end

    def core_frame(term, context, &compute)
      with_head_frame([:core, *term_key(term, context)], &compute)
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

    def known_equal?(left, right, context)
      same_syntax?(left, right) || @success.key?(pair(left, right, context))
    end

    def equivalent?(left, right, context)
      return true if same_syntax?(left, right)
      key = pair(left, right, context)
      return true if @success[key]
      return false unless yield

      @success[key] = true
    end

    def arguments_match?(left, right, context)
      key = pair(left, right, context)
      return false if @failed_arguments[key]
      return true if yield

      @failed_arguments[key] = true
      false
    end

    private

    def term_key(term, context)
      id = @index.id(term)
      [id, @index.context_id(context, id)]
    end

    def pair(left, right, context)
      a, b = [@index.id(left), @index.id(right)].minmax
      [a, b, @index.context_id(context, a, b)]
    end
  end
end
