# frozen_string_literal: true

module MiniLean
  # 同じ形の部分式に同じ番号を振る。配列を丸ごとハッシュ化すると、
  # 共有している証明を参照の数だけたどってしまう。
  class TermIndex
    def initialize
      @by_object = {}.compare_by_identity
      @by_shape = {}
      @ranges = []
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
        children.reverse_each do |child|
          stack << child if composite?(child) && !@by_object.key?(child)
        end
        next unless stack.last.equal?(current)

        key = [current.class]
        children.each do |child|
          # 整数リテラルと子の番号を別の種類として記録する。
          key << (composite?(child) ? [:child, @by_object.fetch(child)] : child)
        end
        @by_object[current] = @by_shape[key] ||= @by_shape.length
        @ranges[@by_object[current]] ||= loose_range(children)
        stack.pop
      end
      @by_object.fetch(root)
    end

    # 外の束縛を一つも参照しない式は、どの文脈でも同じ意味を持つ。
    def context_id(context, *ids)
      id(context) if ids.any? { |i| @ranges[i].positive? }
    end

    def closed_at?(term, depth)
      key = @by_object[term]
      key && @ranges[key] <= depth
    end

    private

    # 必要な外側の束縛の個数。λ、Π、let は本体にだけ束縛を一つ供給する。
    def loose_range(children)
      tag = children.first
      return children[1] + 1 if tag == "var" && children[1].is_a?(Integer)

      count = 0
      children.each_with_index do |child, i|
        next unless composite?(child)
        needed = @ranges.fetch(@by_object.fetch(child))
        needed -= 1 if (i == 2 && (tag == "lam" || tag == "pi")) || (i == 3 && tag == "let")
        count = needed if needed > count
      end
      count
    end

    def composite?(value) = value.is_a?(Array) || value.is_a?(Struct)
  end
end
