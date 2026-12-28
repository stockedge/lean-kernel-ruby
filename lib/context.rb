# frozen_string_literal: true

require_relative "terms"

module MiniLean
  module Context
    LocalAssumption = Struct.new(:type, :name, :info)
    LocalDefinition = Struct.new(:type, :value, :name)

    # 失敗した項を、Lean の LocalContext と同じく自由変数を使う形で読む。
    # 検査中には構築せず、診断を表示するときだけ外側から順に束縛を開く。
    class DiagnosticScope
      include Terms
      Entry = Data.define(:variable, :name, :info, :type, :value, :nondep) do
        def initialize(nondep: false, **fields)
          super(**fields, nondep: nondep)
        end

        # Lean.LocalDecl.value? の読み方。カーネルの簡約は元の value を使う。
        def visible_value(allow_nondep: false)
          value unless nondep && !allow_nondep
        end
      end
      attr_reader :entries, :details

      def initialize(context, locals, details)
        @entries = locals.map do |variable, (type, value, name, info, nondep)|
          Entry.new(variable, name, info || "default", type, value, !!nondep)
        end
        variables = []
        context.reverse_each do |entry|
          case entry
          when LocalAssumption
            type, name, info = entry.to_a
            value = nil
          when LocalDefinition
            type, value, name = entry.to_a
            info = "default"
          else
            type, name, info, value = entry, nil, "default", nil
          end
          variable = ["fvar", Object.new].freeze
          @entries << Entry.new(variable, name, info, substitute_many(type, variables),
                                value && substitute_many(value, variables))
          variables << variable
        end
        @entries.freeze
        @details = details.transform_values do |term|
          term.is_a?(Array) ? substitute_many(term, variables) : term
        end.freeze
      end
    end

    # 外側から順に検査して専用の環境に入れる。元の環境には変数を残さない。
    def in_local_context(entries)
      branch = dup
      branch.with_levels(nil) do
        entries.each { |entry| branch.send(:install_local, entry) }
      end
      branch
    end

    # 開いた項を調べるための局所仮定。ブロックを抜けたら名前は無効になる。
    def assuming(type, value = nil, name: nil, nondep: false)
      raise Error, "nondep requires a value" if nondep && value.nil?
      universe(type)
      check(value, type) unless value.nil?
      x = ["fvar", Object.new]
      @locals[x] = [type, value]
      @locals[x].push(name, "default", nondep) if name || nondep
      begin
        yield x
      ensure
        @locals.delete(x)
      end
    end

    private

    def install_local(entry)
      variable = entry.variable
      raise Error, "expected a free variable" unless variable in ["fvar", _]
      raise Error, "duplicate free variable" if @locals.key?(variable)

      universe(entry.type)
      check(entry.value, entry.type) unless entry.value.nil?
      raise Error, "nondep requires a value" if entry.nondep && entry.value.nil?
      @locals[variable] = [entry.type, entry.value, entry.name, entry.info, entry.nondep]
    end

    # 各定義の型と値は、その名前を追加する前の文脈で検査する。
    def infer_let(term, context)
      definitions = []
      while term.is_a?(Array) && term.first == "let"
        valid = term.size == 4 || (term[4].is_a?(String) && (term.size == 5 || term.drop(5) == [true]))
        raise Error, "invalid let" unless valid
        _, type, value, term, name = term
        universe(type, context)
        check(value, type, context, mismatch_kind: :letTypeMismatch, let_name: name)
        # 公式の infer_let は式の nondep を局所宣言に引き継がない。
        entry = LocalDefinition.new(type, value, name)
        definitions << entry
        context = [entry, *context]
      end
      result = cheap_beta(infer(term, context))
      definitions.reverse_each { |entry| result = close_let(entry, result) }
      result
    end

    # 先頭の λ が引数を選ぶか、すべて捨てる場合だけ簡約する。
    def cheap_beta(type)
      return type unless type.first == "app"
      body, args = spine(type)
      count = 0
      while body.first == "lam" && count < args.size
        body = body[2]
        count += 1
      end
      return type if count.zero?

      if body.first == "var" && body[1] < count
        selected = args.fetch(count - body[1] - 1)
        return app(selected, *args.drop(count))
      end

      # 除去する λ の外の変数は距離だけを調整する。
      lowered = map_vars(body) do |i, depth|
        return type if i >= depth && i < depth + count
        var(i < depth ? i : i - count)
      end
      app(lowered, *args.drop(count))
    end

    # 型に参照が残るときだけ let を保持する。不要なら外側の番号を一段戻す。
    def close_let(entry, result)
      used = false
      lowered = map_vars(result) do |i, depth|
        used = true if i == depth
        var(i > depth ? i - 1 : i)
      end
      used ? bind(entry.type, entry.value, result, name: entry.name) : lowered
    end

    def closed_declaration!
      raise Error, "local context is not empty" unless @locals.empty?
    end

    def local_entry(term)
      @locals.fetch(term) { raise Error, "unknown free variable" }
    end
  end
end
