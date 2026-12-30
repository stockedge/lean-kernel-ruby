# frozen_string_literal: true

module MiniLean
  module Names
    module_function

    # Lean.Name を正確に表す木。表示文字列を分割しないため、文字列成分中の
    # ドットや数字を階層・数値成分と取り違えない。
    class StructuredName
      attr_reader :kind, :parent, :value

      def self.anonymous
        @anonymous ||= new(:anonymous, nil, nil)
      end

      def self.str(parent, value)
        new(:str, parent, String(value).dup.freeze)
      end

      def self.num(parent, value)
        value = Integer(value)
        raise ArgumentError, "Lean Name numeric components are natural numbers" if value.negative?
        new(:num, parent, value)
      end

      def initialize(kind, parent, value)
        @kind, @parent, @value = kind, parent, value
        freeze
      end

      def ==(other)
        other.is_a?(StructuredName) && [kind, parent, value] == [other.kind, other.parent, other.value]
      end
      alias eql? ==

      def hash
        [kind, parent, value].hash
      end

      def components
        kind == :anonymous ? [] : [*parent.components, [kind, value]]
      end

      def self.from_components(parts)
        parts.reduce(anonymous) do |name, (kind, value)|
          kind == :num ? num(name, value) : str(name, value)
        end
      end

      def erase_macro_scopes
        parts = components
        hygiene = parts.rindex { |kind, value| kind == :str && value == "_hyg" }
        return self unless hygiene

        boundary = parts.take(hygiene).rindex { |kind, value| kind == :str && value == "_@" }
        boundary ? self.class.from_components(parts.take(boundary)) : self
      end

      # Lean.addMacroScope の Name 木を構築する。既存のスコープ列は
      # 現在の macro context に続けて保ち、context が変わればその前に移す。
      def self.add_macro_scope(context, name, scope)
        parts = name.components
        hygiene = parts.rindex { |kind, value| kind == :str && value == "_hyg" }
        marker = hygiene && parts.take(hygiene).rindex { |kind, value| kind == :str && value == "_@" }
        if marker && hygiene
          context_parts = context.components
          context_start = hygiene - context_parts.length
          if context_start >= marker + 1 && parts[context_start...hygiene] == context_parts
            return num(name, scope)
          end
          # _hyg の後ろにある scope 番号を既存 context の直後へ移す。
          prior = parts.take(hygiene) + parts.drop(hygiene + 1)
          scoped = from_components(prior)
          context_parts.each { |part| scoped = part[0] == :num ? num(scoped, part[1]) : str(scoped, part[1]) }
          return num(str(scoped, "_hyg"), scope)
        end

        scoped = str(name, "_@")
        context.components.each do |kind, value|
          scoped = kind == :num ? num(scoped, value) : str(scoped, value)
        end
        num(str(scoped, "_hyg"), scope)
      end

      def append_index_after(index)
        index = Integer(index)
        raise ArgumentError, "Lean Name index must be a natural number" if index.negative?
        suffix = "_#{index}"
        kind == :str ? self.class.str(parent, "#{value}#{suffix}") : self.class.str(self, suffix)
      end

      def to_s
        components.map do |kind, value|
          kind == :num ? value.to_s :
            (value.empty? || value.include?(".") || value.match?(/\A\d+\z/) ? "«#{value}»" : value)
        end.then { |parts| parts.empty? ? "[anonymous]" : parts.join(".") }
      end

      def shape
        return "A" if kind == :anonymous

        "#{kind == :num ? 'N' : 'S'}(#{parent.shape},#{value})"
      end
    end

    # C++ の display_name_core に合わせる。空文字だけは引用符を残す。
    # 表示すると成分の境界が失われるので、環境のキーには使わない。
    def kernel_display(name)
      text = name.to_s
      return text unless text.include?("«")

      components(text).map { |part| part == "" ? "«»" : part }.join(".")
    end

    # カーネルの name::cmp_core は根から順に、成分の種類と値を比較する。
    def lexical_key(parts)
      parts.map { |part| [part.is_a?(Integer) ? 0 : 1, part] }
    end

    # Export.lean の出力を Lean.Name の成分に戻す。
    # a.2 は数値、a.«2» は文字列。«a.b» は全体で一つの文字列。
    def components(name)
      return [] if name == "[anonymous]"

      name.scan(/«[^»]*»|[^.]+/).map do |part|
        if part.match?(/\A[0-9]+\z/)
          part.to_i
        elsif part.start_with?("«~#") && part.end_with?("»")
          # %25BB は文字列 %BB に戻す。順序を逆にすると » に化けてしまう。
          part[3...-1].gsub("%BB", "»").gsub("%25", "%")
        elsif part.start_with?("«") && part.end_with?("»")
          part[1...-1]
        else
          part
        end
      end
    end

    # Name.anonymous は成分のない根。文字列 "[anonymous]" は «[anonymous]» として届く。
    def append_child(parent, child)
      return child if parent == "[anonymous]"

      # 後ろに rec や mk が続くと、スコープの印も通常の文字列成分として出力される。
      prefix = parent
      if parent.include?("_@")
        parts = parent.scan(/«[^»]*»|[^.]+/)
        prefix = parts.map { |part| part == "_@" ? "«_@»" : part }.join(".")
      end
      "#{prefix}.#{child}"
    end

    # Name.appendAfter を、エクスポートされた表示名に対して行う。
    # «a.b» は一点を含む一成分。マクロのスコープは基底名の後ろに残す。
    def append_after(field_name, suffix)
      parts = field_name.scan(/«[^»]*»|[^.]+/)
      # 元の名前にも _@ が入り得る。Lean は末尾のスコープ番号から親へ戻り、
      # 最初に出会う _@ を境界にする。
      scope = parts.rindex("_@") if parts.include?("_hyg")
      return suffix if parts.empty?
      return "#{suffix}.#{field_name}" if scope == 0
      last = scope ? scope - 1 : parts.size - 1
      base = parts.fetch(last)
      parts[last] = case base
                    when "[anonymous]", "«»" then suffix
                    when /\A[0-9]+\z/ then "#{base}.#{suffix}"
                    when /\A«.*»\z/m then "#{base.delete_suffix('»')}#{suffix}»"
                    else "#{base}#{suffix}"
                    end
      parts.join(".")
    end

    def nested_auxiliary(name, serial)
      base = name == "[anonymous]" ? "_nested" : "_nested.#{name}"
      append_after(base, "_#{serial}")
    end

    # Name.replacePrefix と同じく、階層の先頭が一致しない名前は変更しない。
    # 引用された成分の内部にあるドットは、階層の区切りに数えない。
    def replace_prefix(name, prefix, replacement)
      path = components(name)
      parent = components(prefix)
      return name unless path.take(parent.size) == parent

      suffix = name.scan(/«[^»]*»|[^.]+/).drop(parent.size)
      return replacement if suffix.empty?
      return suffix.join(".") if replacement == "[anonymous]"

      append_child(replacement, suffix.join("."))
    end

    # 予約名の判定には根に最も近い成分だけを使う。引用内のドットは区切らない。
    def first_component(name)
      return components(name).first if name.start_with?("«")
      return nil if name == "[anonymous]"

      first = name.partition(".").first
      first.match?(/\A[0-9]+\z/) ? first.to_i : first
    end

    # モジュール照会では末尾しか使わない。引用のない名前では分解を省く。
    def last_component(name)
      return components(name).last if name.end_with?("»")
      return nil if name == "[anonymous]"

      last = name.rpartition(".").last
      last.match?(/\A[0-9]+\z/) ? last.to_i : last
    end
  end
end
