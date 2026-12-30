# frozen_string_literal: true

require_relative "terms"
require_relative "levels"

module MiniLean
  # 同じ形の部分式に同じ番号を振る。配列を丸ごとハッシュ化すると、
  # 共有している証明を参照の数だけたどってしまう。
  class TermIndex
    # 注釈の配列は式の子ではない。内容はそのまま比較し、束縛名も残す。
    Metadata = Data.define(:value)
    OrderedMetadataMap = Data.define(:entries)

    def initialize(ignore_binder_names: false)
      @ignore_binder_names = ignore_binder_names
      # 一時的な式は検査中にも回収できる。番号は下の構造表で一意に決まる。
      @by_object = ObjectSpace::WeakMap.new
      @closed_depth = ObjectSpace::WeakMap.new
      @contexts = ObjectSpace::WeakMap.new
      @next_context = 0
      @by_shape = {}
      @ranges = []
      @heights = []
      @has_fvar = []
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

        children = alpha_parts(children) if @ignore_binder_names
        key = [current.class]
        children.each { |child| key << shape_component(child) }
        @by_object[current] = @by_shape[key] ||= @by_shape.length
        index = @by_object[current]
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
      case parts
      in ["lam" | "pi", _, _, String, info] if Terms::BINDER_INFO.include?(info)
        parts.take(3)
      in ["let", _, _, _, String]
        parts.take(4)
      in ["let", _, _, _, String, true]
        [*parts.take(4), "_", true]
      else parts
      end
    end

    # 子の番号はそのまま使い、項に直接書かれた整数だけに印を付ける。
    def shape_component(child)
      return @by_object[child] if composite?(child)
      return [:literal, child] if child.is_a?(Integer)
      # 索引では :u と Parameter.new(:u) は同じ名前。代入で参照を
      # 比べられるように、元の式に含まれる節は置き換えない。
      Levels.parameter_name(child)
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

    def composite?(value) = value.is_a?(Array) || value.is_a?(Struct)

    # Lean Expr の metadata 比較は KVMap の entry 順を含めて行う。
    # Hash#== は順序を無視するため、索引に使う前に順序付きの形へ変換する。
    def metadata_value(value)
      entries = if value.is_a?(Hash)
                  value.to_a
                elsif value.is_a?(Array) && value.all? { |entry| entry.is_a?(Array) && entry.size == 2 }
                  value
                end
      entries ? OrderedMetadataMap.new(entries) : value
    end
  end

end
