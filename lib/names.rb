# frozen_string_literal: true

module MiniLean
  module Names
    module_function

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

    # 数値成分に文字を連結すると元の数値が失われるため、次の成分に番号を置く。
    def nested_auxiliary(name, serial)
      return "_nested_#{serial}" if name == "[anonymous]"
      return "_nested.#{name}._#{serial}" if last_component(name).is_a?(Integer)

      parts = name.scan(/«[^»]*»|[^.]+/)
      last = parts.pop
      suffix = last.start_with?("«") ? "#{last[0...-1]}_#{serial}»" : "#{last}_#{serial}"
      ["_nested", *parts, suffix].join(".")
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

      [replacement, *suffix].join(".")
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
