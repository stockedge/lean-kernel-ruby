# frozen_string_literal: true

require_relative "terms"

module MiniLean
  module Context
    LocalAssumption = Struct.new(:type, :name, :info)
    LocalDefinition = Struct.new(:type, :value, :name)

    # Lean.LocalContext と同じく、宣言 ID の検索表と挿入順 slot を分けて持つ。
    # erase は ID を検索表から除き、slot は末尾以外なら空きのまま残す。
    class LocalContext
      include Terms

      LocalDecl = Data.define(:index, :fvar_id, :user_name, :type, :binder_info,
                              :value, :nondep, :kind) do
        def is_let(allow_nondep: false)
          !value.nil? && (!nondep || allow_nondep)
        end

        def value?(allow_nondep: false)
          value if is_let(allow_nondep: allow_nondep)
        end

        def set_index(index)
          with(index: index)
        end
      end

      attr_reader :slots

      def self.empty
        new([], {})
      end

      def initialize(slots = [], by_id = nil)
        @slots = slots.dup.freeze
        @by_id = (by_id || slots.compact.to_h { |decl| [decl.fvar_id, decl] }).dup.freeze
        freeze
      end

      def empty?
        @by_id.empty?
      end

      def num_indices
        @slots.size
      end

      # fvar_id は free variable の ID (MiniLean の式なら ["fvar", id])。
      def find?(fvar_id)
        @by_id[id_of(fvar_id)]
      end
      alias find_local_decl find?

      def get!(fvar_id)
        find?(fvar_id) || raise(Error, "unknown free variable")
      end
      alias get_local_decl get!

      def get_type(fvar_id)
        get!(fvar_id).type
      end

      def get_at?(index)
        unless index.is_a?(Integer) && index >= 0 && index < @slots.size
          raise IndexError, "local context index out of bounds"
        end

        @slots[index]
      end

      def get_fvar_ids
        @slots.filter_map { |decl| decl&.fvar_id }.freeze
      end

      def get_fvars
        @slots.filter_map { |decl| ["fvar", decl.fvar_id].freeze if decl }.freeze
      end

      def find_from_user_name?(user_name)
        @slots.reverse_each.find { |decl| decl && decl.user_name == user_name }
      end

      def mk_local_decl(fvar_id, user_name, type, binder_info: :default, kind: :default)
        add_decl(LocalDecl.new(num_indices, id_of(fvar_id), user_name, type, binder_info, nil, false, kind))
      end

      def mk_let_decl(fvar_id, user_name, type, value, nondep: false, kind: :default)
        add_decl(LocalDecl.new(num_indices, id_of(fvar_id), user_name, type, :default, value, nondep, kind))
      end

      def add_decl(decl)
        id = id_of(decl.fvar_id)
        indexed = decl.with(fvar_id: id).set_index(num_indices)
        self.class.new([*@slots, indexed], @by_id.merge(id => indexed))
      end

      def erase(fvar_id)
        id = id_of(fvar_id)
        decl = @by_id[id]
        return self unless decl

        slots = @slots.dup
        slots[decl.index] = nil
        slots.pop while !slots.empty? && slots.last.nil?
        by_id = @by_id.dup
        by_id.delete(id)
        self.class.new(slots, by_id)
      end

      def to_local_entries
        @slots.compact.map do |decl|
          DiagnosticScope::Entry.new(
            variable: ["fvar", decl.fvar_id].freeze,
            name: decl.user_name,
            info: decl.binder_info.to_s,
            type: decl.type,
            value: decl.value,
            nondep: decl.nondep
          )
        end.freeze
      end

      def pop
        return self if @slots.empty?

        last = @slots.last
        return self if last.nil?

        erase(last.fvar_id)
      end

      def mk_lambda(fvars, body, remove_dead_let: false, generalize_nondep_let: false)
        mk_binding(fvars, body, lambda: true, remove_dead_let: remove_dead_let,
                   generalize_nondep_let: generalize_nondep_let)
      end

      def mk_pi(fvars, body, remove_dead_let: false, generalize_nondep_let: false)
        mk_binding(fvars, body, lambda: false, remove_dead_let: remove_dead_let,
                   generalize_nondep_let: generalize_nondep_let)
      end

      private

      def mk_binding(fvars, body, lambda:, remove_dead_let:, generalize_nondep_let:)
        result = body
        fvars.reverse_each do |fvar|
          decl = get!(fvar)
          result = abstract_local(result, ["fvar", decl.fvar_id])
          generalized = decl.nondep && generalize_nondep_let
          value = decl.value unless generalized
          next if remove_dead_let && value && !uses_loose_bvar_zero?(result)

          name = decl.user_name
          name = name.to_s unless name.nil?
          result = if value
                     bind(decl.type, value, result, name: name, nondep: decl.nondep)
                   elsif lambda
                     lam(decl.type, result, name: name, info: decl.binder_info)
                   else
                     pi(decl.type, result, name: name, info: decl.binder_info)
                   end
        end
        result
      end

      def uses_loose_bvar_zero?(term)
        found = false
        map_vars(term) do |index, depth|
          found ||= index == depth
          var(index)
        end
        found
      end

      def id_of(fvar_id)
        fvar_id.is_a?(Array) && fvar_id.first == "fvar" ? fvar_id.fetch(1) : fvar_id
      end
    end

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
      entries = entries.to_local_entries if entries.is_a?(LocalContext)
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

    # 検査済みの定義だけを開く。通常の型検査では各値の照合後に一つずつ呼ぶ。
    def extend_definition(term, context, group)
      _, type, value, _, name = term
      # 公式の infer_let は式の nondep を局所宣言に引き継がない。
      entry = LocalDefinition.new(type, value, name)
      group.parts << entry
      @comparisons ? @comparisons.extend_context(context, entry) : [entry, *context]
    end

    # 連続する let は一段にまとめる。通常は次の型の検査を待ち、
    # 型だけを取り出す経路では定義をすべて開いて本体まで進む。
    def open_definitions(term, context, group, pending, infer_only)
      while term.is_a?(Array) && term.first == "let"
        valid = term.size == 4 || (term[4].is_a?(String) && (term.size == 5 || term.drop(5) == [true]))
        raise Error, "invalid let" unless valid
        unless infer_only
          pending << [:let_type, term, group]
          return [term[1], context]
        end
        context = extend_definition(term, context, group)
        term = term[3]
      end
      pending << [:close_lets, group.root, group]
      [term, context]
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

    # 型が参照する定義から、さらにその型と値が参照する定義へさかのぼる。
    def close_definitions(definitions, result)
      used = Array.new(definitions.size, false)
      mark_dependencies(result, definitions.size, used)
      definitions.each_index.reverse_each do |index|
        next unless used[index]
        entry = definitions[index]
        mark_dependencies(entry.type, index, used)
        mark_dependencies(entry.value, index, used)
      end

      # kept[i] は先頭 i 個のうち残す個数。定義自身はその型や値から見えない。
      kept = [0]
      used.each { |live| kept << kept.last + (live ? 1 : 0) }
      result = reindex_lets(result, definitions.size, kept)
      definitions.each_index.reverse_each do |index|
        next unless used[index]
        entry = definitions[index]
        type = reindex_lets(entry.type, index, kept)
        value = reindex_lets(entry.value, index, kept)
        result = bind(type, value, result, name: entry.name)
      end
      result
    end

    def mark_dependencies(term, count, used)
      map_vars(term) do |i, depth|
        distance = i - depth
        used[count - 1 - distance] = true if distance.between?(0, count - 1)
        var(i)
      end
    end

    def reindex_lets(term, count, kept)
      return term if kept[count] == count
      map_vars(term) do |i, depth|
        next var(i) if i < depth
        index = count - 1 - (i - depth)
        next var(i - count + kept[count]) if index.negative?

        var(depth + kept[count] - 1 - kept[index])
      end
    end

    def closed_declaration!
      raise Error, "local context is not empty" unless @locals.empty?
    end

    def local_entry(term)
      @locals.fetch(term) { raise Error, "unknown free variable" }
    end
  end
end
