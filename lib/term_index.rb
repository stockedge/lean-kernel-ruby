# frozen_string_literal: true

require_relative "terms"
require_relative "levels"
require_relative "metadata_syntax"

module MiniLean
  # 同じ形の部分式に同じ番号を振る。配列を丸ごとハッシュ化すると、
  # 共有している証明を参照の数だけたどってしまう。
  class TermIndex
    PACKED_SHAPE_THRESHOLD = 1024
    # Keep common free-variable summaries in an immediate Integer. Terms with a
    # free index outside this range retain an overflow bit and use an exact
    # slow-path query, because binders can shift them into the small range.
    FREE_INDEX_BIT_LIMIT = 56
    FREE_INDEX_MASK = (1 << FREE_INDEX_BIT_LIMIT) - 1
    FREE_INDEX_OVERFLOW = 1 << FREE_INDEX_BIT_LIMIT
    # 注釈の配列は式の子ではない。内容はそのまま比較し、束縛名も残す。
    Metadata = Data.define(:value)
    OrderedMetadataMap = Data.define(:entries)

    def initialize(ignore_binder_names: false, summarize_free_indices: false)
      @ignore_binder_names = ignore_binder_names
      @summarize_free_indices = summarize_free_indices
      # 一時的な式は検査中にも回収できる。番号は下の構造表で一意に決まる。
      @by_object = ObjectSpace::WeakMap.new
      @closed_depth = ObjectSpace::WeakMap.new
      @contexts = ObjectSpace::WeakMap.new
      @next_context = 0
      @class_ids = {}
      @leaf_ids = {}
      @packed_shape_keys = false
      @by_shape = {}
      @ranges = []
      @heights = []
      @has_fvar = []
      @free_index_summaries = []
    end

    def id(root)
      return @by_object[root] if @by_object.key?(root)

      # 子の番号がそろうまで親をスタックに残す。深い項でも再帰しない。
      stack = [root]
      until stack.empty?
        current = stack.last
        if @by_object.key?(current)
          stack.pop
          next
        end
        children = current.is_a?(Struct) ? current.to_a : current
        if children.first == "mdata" && children.size == 3
          children = ["mdata", Metadata.new(metadata_value(children[1])), children[2]]
        end
        children.reverse_each do |child|
          stack << child if composite?(child) && !@by_object.key?(child)
        end
        next unless stack.last.equal?(current)

        children = @ignore_binder_names ? alpha_parts(children) : Terms.strict_parts(children)
        key = shape_key(current.class, children)
        if !@packed_shape_keys && @by_shape.length >= PACKED_SHAPE_THRESHOLD
          compact_shape_keys!
          key = packed_shape_key(current.class, children)
        end
        index = @by_shape[key]
        if index.nil?
          index = @by_shape.length
          @by_shape[key] = index
        end
        @by_object[current] = index
        unless @ranges[index]
          # 変数番号をずらしても式の高さは変わらない。型の再利用候補を絞るために使う。
          if @ignore_binder_names
            height = 1
            children.each do |child|
              next unless composite?(child)
              height = [height, 1 + @heights.fetch(@by_object[child])].max
            end
            @heights[index] = height
          end
          if children.first == "mdata" && composite?(children[2])
            # 注釈の内容は形の識別にだけ使い、変数の情報は本体から受け継ぐ。
            body = @by_object[children[2]]
            @ranges[index] = @ranges.fetch(body)
            @has_fvar[index] = @has_fvar.fetch(body)
          else
            @ranges[index] = loose_range(children)
            @has_fvar[index] = children.first == "fvar" || children.any? do |child|
              composite?(child) && @has_fvar.fetch(@by_object[child])
            end
          end
          @free_index_summaries[index] = free_index_summary(children) if @summarize_free_indices
        end
        stack.pop
      end
      @by_object[root]
    end

    # 外の束縛を一つも参照しない式は、どの文脈でも同じ意味を持つ。
    def context_id(context, *ids)
      return unless ids.any? { |i| @ranges[i].positive? }
      scope(context)
    end

    def scope(context)
      # 別々の λ で導入した x は、名前も型も同じでも別の局所変数。
      # 文脈の配列を構造で比較せず、束縛を開くたびに固有の番号を割り当てる。
      @contexts[context] ||= (@next_context += 1)
    end

    # 公式版では、開いた束縛に対応する番号だけが fvar に置き換わる。
    def has_local?(term, context_size = nil)
      index = id(term)
      return true if @has_fvar[index]
      return false if @ranges[index].zero? || context_size == 0
      return true if context_size.nil? || @ranges[index] <= context_size

      references_context?(term, context_size)
    end

    def closed_at?(term, depth)
      key = @by_object[term]
      return @ranges[key] <= depth if key

      bound = @closed_depth[term]
      bound && bound <= depth
    end

    # 番号をまだ振っていない中間式でも、shift で確認した深さを使える。
    def remember_closed(term, depth)
      @closed_depth[term] = depth
    end

    def alpha_height(term)
      @heights.fetch(id(term))
    end

    def loose_variable?(term, depth)
      @ranges.fetch(id(term)) > depth
    end

    # Small bitset of exact free de Bruijn indices relative to the term root.
    # Return nil when the summary contains only indices beyond the bounded
    # bitset, or any overflow marker: a later binder can shift a large index
    # down into the represented range. Callers then use the exact fallback.
    def nearest_free_index(term)
      return unless @summarize_free_indices

      summary = @free_index_summaries.fetch(id(term))
      return if (summary & FREE_INDEX_OVERFLOW).positive?

      bits = summary & FREE_INDEX_MASK
      return if bits.zero?

      (bits & -bits).bit_length - 1
    end

    private

    # 範囲外の番号が混じる場合だけ、最大の番号以外も調べる。
    # 内側で d 個の束縛を通ったとき、文脈を指す番号は d から d + size - 1。
    def references_context?(root, size)
      pending = [[root, 0]]
      seen = {}
      until pending.empty?
        term, depth = pending.pop
        index = id(term)
        needed = @ranges[index] - depth
        next if needed <= 0
        return true if needed <= size

        key = [index, depth]
        next if seen[key]
        seen[key] = true
        Terms::VARIABLE_CHILDREN[term.first]&.each do |position, increment|
          pending << [term[position], depth + increment]
        end
      end
      false
    end

    # 推論・簡約結果を共有するときに表示名を除く。let の nondep は残す。
    # 不正な引数指定を正しい式と同じキーにすると、入力検査を飛ばしてしまう。
    def alpha_parts(parts)
      Terms.alpha_parts(parts)
    end

    # 子の番号はそのまま使い、項に直接書かれた整数だけに印を付ける。
    def shape_component(child)
      return @by_object[child] if composite?(child)
      return [:literal, child] if child.is_a?(Integer)
      # 索引では :u と Parameter.new(:u) は同じ名前。代入で参照を
      # 比べられるように、元の式に含まれる節は置き換えない。
      Levels.parameter_name(child)
    end

    # 一つの比較で式が多い場合も、形ごとに Ruby Array を保持しない。
    # node / leaf / class の tag を下位 bits に分けてから固定幅で詰めるため、
    # 異なる tag の値が同じキーになることはない。
    def shape_key(klass, children)
      return packed_shape_key(klass, children) if @packed_shape_keys

      key = [klass]
      children.each { |child| key << (composite?(child) ? @by_object[child] : shape_component(child)) }
      key
    end

    def packed_shape_key(klass, children)
      tokens = [((@class_ids[klass] ||= @class_ids.length) << 2) | 2]
      children.each do |child|
        token = if composite?(child)
                  @by_object[child] << 2
                else
                  ((@leaf_ids[shape_component(child)] ||= @leaf_ids.length) << 2) | 1
                end
        tokens << token
      end
      tokens.pack("Q<*").freeze
    end

    def compact_shape_keys!
      compact = {}
      @by_shape.each do |old_key, index|
        klass, *children = old_key
        tokens = [((@class_ids[klass] ||= @class_ids.length) << 2) | 2]
        children.each do |child|
          token = if child.is_a?(Integer)
                    child << 2
                  else
                    ((@leaf_ids[child] ||= @leaf_ids.length) << 2) | 1
                  end
          tokens << token
        end
        compact[tokens.pack("Q<*").freeze] = index
      end
      @by_shape = compact
      @packed_shape_keys = true
    end

    # 必要な外側の束縛の個数。λ、Π、let は本体にだけ束縛を一つ供給する。
    def loose_range(children)
      tag = children.first
      return children[1] + 1 if tag == "var" && children[1].is_a?(Integer)

      count = 0
      children.each_with_index do |child, i|
        next unless composite?(child)
        needed = @ranges.fetch(@by_object[child])
        needed -= 1 if (i == 2 && (tag == "lam" || tag == "pi")) || (i == 3 && tag == "let")
        count = needed if needed > count
      end
      count
    end

    # A child under one binder loses its free index 0 and shifts every other
    # free index down by one. Overflow stays marked: it may cross into the
    # represented range under later binders, so the exact caller falls back.
    def free_index_summary(children)
      return free_index_leaf(children[1]) if children.first == "var"

      summary = 0
      Terms::VARIABLE_CHILDREN[children.first]&.each do |position, increment|
        child = children[position]
        next unless composite?(child)

        child_bits = @free_index_summaries.fetch(@by_object[child])
        summary |= child_bits & FREE_INDEX_OVERFLOW
        summary |= (child_bits & FREE_INDEX_MASK) >> increment
      end
      summary
    end

    def free_index_leaf(index)
      return 0 if index.is_a?(Integer) && index.negative?
      return FREE_INDEX_OVERFLOW unless index.is_a?(Integer) && index < FREE_INDEX_BIT_LIMIT

      1 << index
    end

    def composite?(value) = value.is_a?(Array) || value.is_a?(Struct)

    # Lean Expr の metadata 比較は KVMap の entry 順を含める。
    def metadata_value(value)
      entries = MetadataSyntax.canonical_metadata_map(value)
      entries.is_a?(Array) ? OrderedMetadataMap.new(entries) : entries
    end
  end

end
