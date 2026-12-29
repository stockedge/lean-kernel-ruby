# frozen_string_literal: true

module MiniLean
  module Names
    module_function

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
