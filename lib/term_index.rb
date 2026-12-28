# frozen_string_literal: true

module MiniLean
  # 同じ形の部分式に同じ番号を振る。配列を丸ごとハッシュ化すると、
  # 共有している証明を参照の数だけたどってしまう。
  class TermIndex
    def initialize
      @by_object = {}.compare_by_identity
      @by_shape = {}
      @open = {}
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
        @open[@by_object[current]] = children.first == "var" || children.any? do |child|
          composite?(child) && @open[@by_object.fetch(child)]
        end
        stack.pop
      end
      @by_object.fetch(root)
    end

    # 束縛変数を含まない式は、この検査の間どの文脈でも同じ意味を持つ。
    def context_id(context, *ids)
      id(context) if ids.any? { |i| @open[i] }
    end

    private

    def composite?(value) = value.is_a?(Array) || value.is_a?(Struct)
  end
end
