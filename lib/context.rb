# frozen_string_literal: true

require_relative "terms"
require_relative "names"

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

        def has_value?(allow_nondep: false)
          !value?(allow_nondep: allow_nondep).nil?
        end

        def is_nondep?
          !value.nil? && nondep
        end

        def is_implementation_detail?
          kind != :default
        end

        def set_index(index)
          with(index: index)
        end

        def set_type(type)
          with(type: type)
        end

        def set_value(value)
          self.value.nil? ? self : with(value: value)
        end

        def set_nondep(nondep)
          self.value.nil? ? self : with(nondep: nondep)
        end

        def set_user_name(user_name)
          with(user_name: user_name)
        end

        def set_kind(kind)
          with(kind: kind)
        end

        def set_binder_info(binder_info)
          raise Error, "cannot set binder info on a let declaration" if is_let(allow_nondep: true)
          raise Error, "invalid binder info" unless Terms::BINDER_INFO.include?(binder_info.to_s)

          with(binder_info: binder_info)
        end

        def to_expr
          ["fvar", fvar_id].freeze
        end

        def is_aux_decl?
          kind == :aux_decl
        end
      end

      attr_reader :slots, :aux_decl_to_full_name

      def self.empty
        new([], {}, {})
      end

      def initialize(slots = [], by_id = nil, aux_decl_to_full_name = {})
        @slots = slots.dup.freeze
        @by_id = (by_id || slots.compact.to_h { |decl| [decl.fvar_id, decl] }).dup.freeze
        @aux_decl_to_full_name = aux_decl_to_full_name.dup.freeze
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

      def contains?(fvar_id)
        @by_id.key?(id_of(fvar_id))
      end

      def get!(fvar_id)
        find?(fvar_id) || raise(Error, "unknown free variable")
      end
      alias get_local_decl get!

      def get_type(fvar_id)
        get!(fvar_id).type
      end

      def get_aux_decl_full_name?(fvar_id)
        @aux_decl_to_full_name[id_of(fvar_id)]
      end

      def get_from_user_name!(user_name)
        find_from_user_name?(user_name) || raise(Error, "unknown local declaration #{user_name.inspect}")
      end

      def uses_user_name?(user_name)
        !find_from_user_name?(user_name).nil?
      end

      def get_unused_name(suggestion)
        if suggestion.is_a?(Names::StructuredName)
          suggestion = suggestion.erase_macro_scopes
          return suggestion unless uses_user_name?(suggestion)

          suffix = 1
          loop do
            candidate = suggestion.append_index_after(suffix)
            return candidate unless uses_user_name?(candidate)

            suffix += 1
          end
        end

        suggestion = suggestion.to_s
        return suggestion unless uses_user_name?(suggestion)

        suffix = 1
        loop do
          candidate = append_index_after(suggestion, suffix)
          return candidate unless uses_user_name?(candidate)

          suffix += 1
        end
      end

      def last_decl
        @slots.last
      end

      def size
        @slots.count { |decl| !decl.nil? }
      end

      def find_decl?
        @slots.each do |decl|
          next unless decl

          result = yield decl
          return result if result
        end
        nil
      end

      def find_decl_rev?
        @slots.reverse_each do |decl|
          next unless decl

          result = yield decl
          return result if result
        end
        nil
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
        raise Error, "invalid binder info" unless BINDER_INFO.include?(binder_info.to_s)

        add_decl(LocalDecl.new(num_indices, id_of(fvar_id), user_name, type, binder_info, nil, false, kind))
      end

      # C++ local_ctx can carry its private Rec marker, which is not a public
      # Lean Expr.BinderInfo constructor. Keep it behind this explicit API.
      def mk_internal_local_decl(fvar_id, user_name, type, binder_info: :rec, kind: :default)
        unless BINDER_INFO.include?(binder_info.to_s) || binder_info == :rec
          raise Error, "invalid internal binder info"
        end

        add_decl(LocalDecl.new(num_indices, id_of(fvar_id), user_name, type, binder_info, nil, false, kind))
      end

      def mk_let_decl(fvar_id, user_name, type, value, nondep: false, kind: :default)
        add_decl(LocalDecl.new(num_indices, id_of(fvar_id), user_name, type, :default, value, nondep, kind))
      end

      def add_decl(decl)
        id = id_of(decl.fvar_id)
        indexed = decl.with(fvar_id: id).set_index(num_indices)
        self.class.new([*@slots, indexed], @by_id.merge(id => indexed), @aux_decl_to_full_name)
      end

      def mk_aux_decl(fvar_id, user_name, type, full_name)
        id = id_of(fvar_id)
        decl = LocalDecl.new(num_indices, id, user_name, type, :default, nil, false, :aux_decl)
        self.class.new([*@slots, decl], @by_id.merge(id => decl),
                       @aux_decl_to_full_name.merge(id => full_name))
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
        aux_names = @aux_decl_to_full_name.dup
        aux_names.delete(id) if decl.is_aux_decl?
        self.class.new(slots, by_id, aux_names)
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

      def set_user_name(fvar_id, user_name)
        modify_local_decl(fvar_id) { |decl| decl.set_user_name(user_name) }
      end

      def rename_user_name(from_name, to_name)
        decl = find_from_user_name?(from_name)
        return self unless decl

        set_user_name(decl.fvar_id, to_name)
      end

      def set_kind(fvar_id, kind)
        modify_local_decl(fvar_id) { |decl| decl.set_kind(kind) }
      end

      def set_binder_info(fvar_id, binder_info)
        modify_local_decl(fvar_id) { |decl| decl.set_binder_info(binder_info) }
      end

      def set_type(fvar_id, type)
        modify_local_decl(fvar_id) { |decl| decl.set_type(type) }
      end

      def modify_local_decl(fvar_id)
        decl = find?(fvar_id)
        return self unless decl

        replace_decl(decl, yield(decl))
      end

      def modify_local_decls
        slots = @slots.dup
        by_id = @by_id.dup
        @slots.each_with_index do |decl, index|
          next unless decl

          updated = validate_updated_decl(decl, yield(decl))
          slots[index] = updated
          by_id[updated.fvar_id] = updated
        end
        self.class.new(slots, by_id, @aux_decl_to_full_name)
      end

      def mk_lambda(fvars, body, remove_dead_let: false, generalize_nondep_let: false)
        mk_binding(fvars, body, lambda: true, remove_dead_let: remove_dead_let,
                   generalize_nondep_let: generalize_nondep_let)
      end

      def mk_pi(fvars, body, remove_dead_let: false, generalize_nondep_let: false)
        mk_binding(fvars, body, lambda: false, remove_dead_let: remove_dead_let,
                   generalize_nondep_let: generalize_nondep_let)
      end

      def mk_internal_lambda(fvars, body, remove_dead_let: false, generalize_nondep_let: false)
        mk_binding(fvars, body, lambda: true, remove_dead_let: remove_dead_let,
                   generalize_nondep_let: generalize_nondep_let, allow_rec: true)
      end

      def mk_internal_pi(fvars, body, remove_dead_let: false, generalize_nondep_let: false)
        mk_binding(fvars, body, lambda: false, remove_dead_let: remove_dead_let,
                   generalize_nondep_let: generalize_nondep_let, allow_rec: true)
      end

      private

      def replace_decl(original, updated)
        updated = validate_updated_decl(original, updated)
        slots = @slots.dup
        slots[original.index] = updated
        self.class.new(slots, @by_id.merge(updated.fvar_id => updated), @aux_decl_to_full_name)
      end

      def validate_updated_decl(original, updated)
        unless updated.is_a?(LocalDecl) && updated.index == original.index && updated.fvar_id == original.fvar_id
          raise Error, "local declaration updates must preserve index and free-variable ID"
        end

        updated
      end

      def append_index_after(name, index)
        return name.append_index_after(index) if name.is_a?(Names::StructuredName)

        "#{name}_#{index}"
      end

      def mk_binding(fvars, body, lambda:, remove_dead_let:, generalize_nondep_let:, allow_rec: false)
        result = body
        fvars.reverse_each do |fvar|
          decl = get!(fvar)
          result = abstract_local(result, ["fvar", decl.fvar_id])
          generalized = decl.nondep && generalize_nondep_let
          value = decl.value unless generalized
          next if remove_dead_let && value && !uses_loose_bvar_zero?(result)

          name = decl.user_name
          name = name.to_s unless name.nil? || name.is_a?(Names::StructuredName)
          result = if value
                     bind(decl.type, value, result, name: name, nondep: decl.nondep)
                   elsif allow_rec && decl.binder_info == :rec
                     [lambda ? "lam" : "pi", decl.type, result,
                      name.nil? ? Names::StructuredName.anonymous : name, "rec"]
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
        valid_name = Terms.binder_name?(term[4])
        valid = term.size == 4 || (term.size == 5 && valid_name) ||
          (term.size == 6 && valid_name && (term[5] == true || term[5] == false))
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
