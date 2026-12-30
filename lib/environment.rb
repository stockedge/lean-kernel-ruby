# frozen_string_literal: true

module MiniLean
  module Environment
    attr_reader :module_names, :module_imports

    # Lean.Environment.mainModule / setMainModule に対応するヘッダー照会。
    def main_module
      @main_module
    end

    # 環境を破壊的に変えず、新しい main module を持つ枝を返す。
    def set_main_module(name)
      raise TypeError, "main module must be a name string" unless name.is_a?(String)

      extend_environment { |branch| branch.instance_variable_set(:@main_module, name.dup.freeze) }
    end

    # Lean.Environment.getModuleIdx? に対応する。header の moduleNames 配列と同じ添字。
    def module_index_for_module(name)
      @module_names.rindex(name)
    end

    # Kernel.Environment.constants に対応する名前の一覧。コード生成用の補助名は
    # 含めない。固定した宇宙引数ごとに登録された定数も、名前は一度だけ返す。
    def constant_names
      @schemes.keys | @constant_infos.keys | @types.each_key.map { |key| key[1].dup }
    end

    def each_constant
      return enum_for(__method__) unless block_given?

      constant_names.each { |name| yield name, find_constant(name) }
    end

    # 型や本体のコピーを作らず、登録の有無だけを調べる。
    def contains_constant?(name)
      @constant_infos.key?(name) || @schemes.key?(name) || @types.each_key.any? { |key| key[1] == name }
    end

    # 宣言本体と出所は別表で持つ。信頼済み上書きでは定数情報が変わっても
    # Lean の constants.map₁ に残る import 元 index を維持する。
    def record_module_origin(name, index, visibility: :full, public_type: nil, internal_type: nil)
      validate_module_index(index)
      unless contains_constant?(name)
        reject(:unknownConstant, "unknown: #{name}", name: name)
      end
      raise Error, "conflicting source for #{name}" if @origins.key?(name) && @origins[name] != index
      unless %i[full hidden axiom unsafe_axiom].include?(visibility)
        raise Error, "invalid import visibility for #{name}"
      end
      if @import_visibility.key?(name) && @import_visibility[name] != visibility
        raise Error, "conflicting visibility for #{name}"
      end
      # 表示名や暗黙指定の違いだけを許す。型そのものを置き換える権限は与えない。
      if public_type || internal_type
        original = constant_info(name).type
        comparison = ComparisonCache.new
        [public_type, internal_type].compact.each do |type|
          raise Error, "conflicting signature for #{name}" unless comparison.alpha_equal?(original, type)
        end
        @public_types[name] = copy_expression(public_type || original, {}.compare_by_identity)
        @internal_types[name] = copy_expression(internal_type, {}.compare_by_identity) if internal_type
      end
      @origins[name] = index
      @import_visibility[name] = visibility
    end

    # 公開表には型だけを載せる場合がある。非公開の本体をコピーせずに照会する。
    def exported_constant?(name)
      @import_visibility[name] != :hidden && contains_constant?(name)
    end

    # 再検査後の複製にだけ適用する。検索表と簡約規則を同時に切り替える。
    private def restrict_imports(access, header = nil)
      @types.delete_if { |key, _| access[key[1]] == "hidden" }
      @values.delete_if { |key, _| access.fetch(key[1], "full") != "full" }
      access.each do |name, mode|
        next if mode == "full"

        @constant_infos.delete(name)
        [@priorities, @hidden_values, @exported_proofs, @family_details, @recursors, @records,
         @projections, @containers, @restrictions, @declaration_groups].each { |table| table.delete(name) }
        case mode
        when "hidden"
          @public_types.delete(name)
          @internal_types.delete(name)
          @schemes.delete(name)
          @declaration_kinds.delete(name)
          @origins.delete(name)
          @import_visibility.delete(name)
        when "axiom", "unsafe_axiom"
          if @schemes.key?(name)
            levels, type, = @schemes.fetch(name)
            @schemes[name] = [levels, @internal_types.fetch(name, type), nil]
          end
          @declaration_kinds[name] = :axiom
          @restrictions[name] = :unsafe if mode == "unsafe_axiom"
        else
          raise Error, "invalid import mode for #{name}"
        end
      end
      unless header
        @quotient_initialized = false unless contains_constant?("Quot")
        return
      end

      finalize_quotient_import(has_imports: header.has_imports)

      # モジュール番号は環境ごとの配列の添字。再検査用の番号を流用しない。
      @module_names = header.names.map { |name| name.dup.freeze }.freeze
      @origins = @origins.keys.to_h { |name| [name, header.origins.fetch(name)] }
      @extra_origins = {}
      header.extras.each { |name, index| record_extra_origin(name, index) }
    end

    def find_exported_constant(name)
      visibility = @import_visibility[name]
      return if visibility == :hidden

      info = if %i[axiom unsafe_axiom].include?(visibility)
               safety = visibility == :unsafe_axiom ? :unsafe : :safe
               read_constant_info(name, include_opaque: false, as_axiom: safety)
             else
               find_constant(name)
             end
      return unless info

      # 公開用の複製だけに表示名・暗黙指定と証明を反映する。
      info.type = copy_expression(@public_types.fetch(name), {}.compare_by_identity) if @public_types.key?(name)
      if info.kind == :theorem && @exported_proofs.key?(name)
        info.value = copy_expression(@exported_proofs.fetch(name), {}.compare_by_identity)
      end
      info
    end

    # コード生成用の補助名は出所だけを記録し、型検査で参照できる定数にはしない。
    def record_extra_origin(name, index)
      validate_module_index(index)
      previous = @extra_origins[name]
      @extra_origins[name] = index if !previous || index < previous
    end

    # 補助名と同名の宣言を手元で追加できる。保存の判定には宣言の出所だけを使う。
    def imported_declaration?(name) = @origins.key?(name)

    def module_index_for(name)
      if codegen_name?(name)
        @extra_origins[name] || @origins[name]
      else
        @origins[name] || @extra_origins[name]
      end
    end

    def module_name_for(name)
      index = module_index_for(name)
      @module_names.fetch(index) if index
    end

    # 元の環境を残したまま、宣言を追加した環境を返す。
    def extend_environment
      branch = dup
      yield branch
      branch
    end

    # 登録済みの項は共有する。新しい宣言を書き込む表は枝ごとに独立させる。
    private def initialize_copy(source)
      super
      %i[@types @values @schemes @restrictions @priorities @hidden_values @origins @extra_origins
         @import_visibility @exported_proofs @public_types @internal_types
         @declaration_kinds @declaration_groups @family_details @constant_infos
         @recursors @records @projections @containers].each do |table|
        instance_variable_set(table, source.instance_variable_get(table).dup)
      end
      # 検査中の局所仮定や一時的な権限は環境の一部ではない。
      @locals = {}
      @params = []
      @safety = :safe
      @remaining_delta = @reducing = @comparisons = @budget = nil
      @pending_counts = nil
    end

    ConstantInfo = Struct.new(:name, :kind, :levels, :type, :value, :safety, :details, keyword_init: true) do
      def is_definition? = kind == :definition
      def is_axiom? = kind == :axiom
      def is_theorem? = kind == :theorem
      def is_opaque? = kind == :opaque
      def is_inductive? = kind == :inductive
      def is_constructor? = kind == :constructor
      def is_recursor? = kind == :recursor
      def is_quot? = kind == :quotient

      # Lean の isUnsafe は theorem と quotient を除き、unsafe 指定だけを見る。
      def is_unsafe?
        !%i[theorem quotient].include?(kind) && safety == :unsafe
      end

      def is_partial? = kind == :definition && safety == :partial
      def num_lparams = levels.length

      # C++ declaration.h の has_value は theorem を常に値ありと判定する。
      def has_value?(allow_opaque: false)
        is_definition? || is_theorem? || (allow_opaque && is_opaque?)
      end

      # Lean.ConstantInfo.hasValue は theorem も allow_opaque 時だけ含める。
      def has_reducible_value?(allow_opaque: false)
        is_definition? || (allow_opaque && (is_theorem? || is_opaque?))
      end

      # getMajorIdx は recursor の個数情報から引数位置を計算する。
      def major_index
        return unless is_recursor?

        details.fetch(:params) + details.fetch(:motives) + details.fetch(:minors) + details.fetch(:indices)
      end

      # getMajorInduct は先行 Pi をたどり、major premise の型の定数 head を返す。
      def major_inductive
        return unless is_recursor?

        domain = type
        major_index.times do
          raise Error, "invalid recursor type before major premise" unless domain.is_a?(Array) && domain.first == "pi"

          domain = domain[2]
        end
        raise Error, "invalid recursor major premise" unless domain.is_a?(Array) && domain.first == "pi"

        head = domain[1]
        head = head[1] while head.is_a?(Array) && head.first == "app"
        raise Error, "invalid recursor major inductive" unless head.is_a?(Array) && head.first == "const"

        head[1]
      end
    end

    def find_constant(name)
      constant_info(name, include_opaque: true)
    rescue Error => error
      raise unless error.kind == :unknownConstant
      nil
    end

    # Lean.Environment.isConstructor は定数情報の種別だけを見る。
    def constructor?(name)
      find_constant(name)&.kind == :constructor
    end

    # Lean.Environment.isSafeDefinition は safe な通常定義だけを true にする。
    # theorem、opaque、axiom、unsafe/partial 定義は false。
    def safe_definition?(name)
      info = find_constant(name)
      info&.kind == :definition && info.safety == :safe
    end

    # 宣言時の型と本体を調べる。展開規則を変更せず、呼び出し元には独立した木を渡す。
    def constant_info(name, include_opaque: false)
      read_constant_info(name, include_opaque: include_opaque)
    end

    private def read_constant_info(name, include_opaque:, as_axiom: nil)
      if (stored = @constant_infos[name])
        return Environment::ConstantInfo.new(name: stored.name.dup, kind: :axiom, levels: stored.levels.dup,
                                              type: copy_expression(stored.type, {}.compare_by_identity),
                                              value: nil, safety: as_axiom, details: {}) if as_axiom

        memo = {}.compare_by_identity
        info = Environment::ConstantInfo.new(
          name: stored.name.dup, kind: stored.kind, levels: stored.levels.dup,
          type: copy_expression(stored.type, memo), value: copy_expression(stored.value, memo),
          safety: stored.safety, details: copy_expression(stored.details, memo)
        )
        info.value = nil if %i[theorem opaque].include?(info.kind) && !include_opaque
        return info
      end

      if @schemes.key?(name)
        levels, type, value = @schemes.fetch(name)
      else
        key = @types.each_key.find { |term| term[1] == name }
        reject(:unknownConstant, "unknown: #{name}", name: name) unless key
        levels, type, value = [], @types.fetch(key), @values[key]
      end
      if as_axiom
        return ConstantInfo.new(name: name.dup, kind: :axiom, levels: levels.dup,
                                type: copy_expression(type, {}.compare_by_identity), safety: as_axiom, details: {})
      end
      kind = @declaration_kinds.fetch(name, value ? :definition : :axiom)
      # ConstantInfo.value? の公開範囲とカーネルの展開規則は別。
      value = nil if kind == :theorem && !include_opaque
      value ||= @hidden_values[name] if include_opaque
      memo = {}.compare_by_identity
      ConstantInfo.new(name: name.dup, kind: kind, levels: levels.dup,
                       type: copy_expression(type, memo), value: copy_expression(value, memo),
                       safety: @restrictions.fetch(name, :safe),
                       details: copy_expression(declaration_details(name, kind), memo))
    end

    # unsafe 公理だけは型にも unsafe 宣言を使える。
    def unsafe_axiom(name, levels, type)
      previous = [@safety, @remaining_delta]
      @safety = :unsafe
      @remaining_delta = nil
      key = polymorphic(name, levels, type)
      @restrictions[name] = :unsafe
      key
    ensure
      @safety, @remaining_delta = previous
    end

    # 不透明宣言の unsafe は登録後の参照を制限する。検査自体は safe で行う。
    def unsafe_opaque(name, levels, type, body, all: nil)
      raise Error, "missing opaque body" if body.nil?

      key = polymorphic(name, levels, type, body, opaque: true, all: all)
      @restrictions[name] = :unsafe
      key
    end

    # 単独の defnDecl が自分自身を参照できるのは unsafe の場合だけ。
    def definition(name, type, body, levels: [], safety: :safe, hint: 0, all: nil)
      raise Error, "missing definition body" if body.nil?
      case safety
      when :unsafe
        mutual({ name => [type, body, hint, all] }, levels: levels, safety: :unsafe)
        const(name, *levels)
      when :safe, :partial
        key = polymorphic(name, levels, type, body, hint: hint, all: all)
        @restrictions[name] = :partial if safety == :partial
        key
      else
        raise Error, "invalid definition safety"
      end
    end

    def unsafe_mutual(definitions) = mutual(definitions, safety: :unsafe)

    # 公式の add_mutual は検査を省略する経路でも、この二条件を先に確認する。
    private def validate_mutual_group(entries, safety)
      raise Error, "invalid empty mutual definition" if entries.empty?
      return if %i[unsafe partial].include?(safety)

      raise Error, "invalid mutual definition, declaration is not tagged as unsafe/partial"
    end

    # 型は旧環境で検査し、本体は全員を仮登録した環境で検査する。
    # 名前の重複を検出できるように、Hash のほかにペアの配列も受け取る。
    def mutual(definitions, safety:, levels: [], delta_limit: nil)
      closed_declaration!
      entries = definitions.to_a
      validate_mutual_group(entries, safety)
      unless delta_limit.nil? || (delta_limit.is_a?(Integer) && delta_limit.positive?)
        raise Error, "invalid delta limit"
      end

      previous = [@safety, @remaining_delta]
      saved = [@schemes, @restrictions, @priorities, @declaration_groups].map(&:dup)
      @safety = safety
      @remaining_delta = delta_limit
      with_levels(levels) do
        entries = check_mutual_headers(entries, safety, levels)
        entries.each do |name, (type, body, hint, all)|
          @schemes[name] = [levels.dup.freeze, type, body]
          remember_group(name, all)
          @restrictions[name] = safety
          register_hint(name, hint || 0)
        end
        # 全員の名前が見える新しい環境で、本体専用の表を作る。
        with_comparisons do
          entries.each do |name, (type, body)|
            validate_closed(name, body)
            check(body, type, mismatch_kind: :declTypeMismatch)
          end
        end
      end
      committed = true
    rescue Error => error
      error.capture_environment(self)
      raise
    rescue SystemStackError
      raise Error, "recursive definition exceeded stack depth"
    ensure
      @schemes, @restrictions, @priorities, @declaration_groups = saved if saved && !committed
      @safety, @remaining_delta = previous if previous
    end

    # 旧環境で型を調べる間だけ、各宣言の推論結果を共有する。
    private def check_mutual_headers(entries, safety, levels)
      seen = {}
      with_comparisons do
        entries.map do |entry|
          name, fields = mutual_entry(entry, safety, levels)
          type = fields.first
          if seen.key?(name)
            raise Error, "invalid mutual definition, duplicate declaration name '#{Names.kernel_display(name)}'"
          end
          seen[name] = true
          check_name(name)
          validate_parameters(levels)
          validate_closed(name, type)
          universe(type)
          [name, fields]
        end
      end
    end

    # add_decl_core は各宣言に注釈を持つ。教材の短縮形では全員が同じ注釈を使う。
    private def mutual_entry(entry, safety, levels)
      return entry unless entry.is_a?(Hash)

      unless entry.fetch(:safety, :safe) == safety
        raise Error, "invalid mutual definition, declarations must have the same safety annotation"
      end
      unless entry.fetch(:levels, []) == levels
        raise Error, "invalid mutual definition, declarations must have the same universe level parameters"
      end
      [entry.fetch(:name), [entry.fetch(:type), entry.fetch(:value), entry.fetch(:hint, 0), entry[:all]]]
    end

    def polymorphic(name, params, type, body = nil, opaque: false, hint: 0, all: nil)
      closed_declaration!
      check_name(name)
      validate_parameters(params)
      with_levels(params) do
        with_comparisons do
          validate_closed(name, type)
          universe(type)
          unless body.nil?
            validate_closed(name, body)
            check(body, type, mismatch_kind: :declTypeMismatch)
          end
        end
      end
      register_hint(name, hint) if body && !opaque
      remember_group(name, all) if body
      @schemes[name] = [params.dup.freeze, type, opaque ? nil : body]
      remember_hidden(name, :opaque, body) if opaque && body
      const(name, *params)
    end

    # 同じ定理が複数のモジュールに現れた場合も、全証明を登録前に検査する。
    def theorem(name, type, proof, levels: [], alternatives: [], exported_alternative: nil, all: nil)
      closed_declaration!
      check_name(name)
      validate_parameters(levels)
      with_levels(levels) do
        with_comparisons do
          validate_closed(name, type)
          universe(type)
          # 公式の is_prop は検査後に推論専用の表で Sort を求め直す。
          unless proposition?(type, [])
            reject(:thmTypeIsNotProp, "expected proposition", name: name, term: type)
          end
          [proof, *alternatives].each do |candidate|
            raise Error, "missing proof" if candidate.nil?
            validate_closed(name, candidate)
            check(candidate, type, mismatch_kind: :declTypeMismatch)
          end
        end
      end
      # 未検査の本体を渡せないように、検査済み候補の番号だけを受け取る。
      if exported_alternative
        @exported_proofs[name] = alternatives.fetch(exported_alternative)
      end
      @schemes[name] = [levels.dup.freeze, type, proof]
      remember_group(name, all)
      @declaration_kinds[name] = :theorem
      register_hint(name, :opaque)
      const(name, *levels)
    rescue Error => error
      error.capture_declaration(:theorem, { name: name, type: type })
      raise
    end

    # 生成された宣言の型を同じ安全性区分で照合する。宣言を追加する権限は渡さない。
    def verify_signature(name, levels, type, unsafe: false)
      previous = [@safety, @remaining_delta]
      expected = unsafe ? :unsafe : nil
      raise Error, "unexpected safety: #{name}" unless @restrictions[name] == expected
      @safety = :unsafe if unsafe
      @remaining_delta = nil if unsafe
      with_levels(levels) do
        universe(type)
        check(const(name, *levels), type)
      end
    ensure
      @safety, @remaining_delta = previous
    end

    # 比較用に宣言時の宇宙変数名を返す。呼び出し元から環境を変更させない。
    def level_params(name)
      return @schemes.fetch(name).first.dup if @schemes.key?(name)
      return [] if @types.each_key.any? { |key| key[1] == name }

      reject(:unknownConstant, "unknown: #{name}", name: name)
    end

    def with_levels(params)
      previous = @params
      @params = params
      yield
    ensure
      @params = previous
    end

    private

    # Lean の all は入力の注記。実際に同時検査した名前とは限らない。
    def remember_group(name, all)
      @declaration_groups[name] = all.map { |member| member.dup.freeze }.freeze if all
    end

    def declaration_details(name, kind)
      case kind
      when :definition, :theorem, :opaque
        details = { all: @declaration_groups.fetch(name) { [name] } }
        details[:hint] = declaration_hint(name) if kind == :definition
        details
      when :quotient
        { quot_kind: Quotient::KINDS.fetch(name) }
      else
        @family_details.fetch(name, {})
      end
    end

    def validate_module_index(index)
      return if index.is_a?(Integer) && index.between?(0, @module_names.length - 1)

      raise Error, "invalid module index"
    end

    # Lean の looksLikeCodegenName は末尾の名前成分だけを見る。
    def codegen_name?(name)
      last = Names.last_component(name)
      return false unless last.is_a?(String)

      last == "_boxed" || last == "_redArg" ||
        last.start_with?("_closed_", "_lam_", "_elambda", "_cstage")
    end

    def remember_hidden(name, kind, value)
      @declaration_kinds[name] = kind
      @hidden_values[name] = value
    end

    # 登録後に呼び出し元が配列を編集しても、検査した時点の宣言を保持する。
    # 元の入力には freeze をかけず、共有を保って複製した側だけを固定する。
    def declaration_snapshot(data)
      memo = {}.compare_by_identity
      snapshot = copy_expression(data, memo)
      memo.each_value(&:freeze)
      snapshot
    end

    # 同じ部分式を参照ごとに複製すると、大きな証明でサイズが急増する。
    def copy_expression(node, memo)
      pending = []
      copy = lambda do |item|
        case item
        when Array, Hash
          memo[item] ||= begin
            pending << item
            item.is_a?(Array) ? [] : {}
          end
        when String then memo[item] ||= item.dup
        else item
        end
      end
      root = copy.call(node)
      until pending.empty?
        source = pending.pop
        target = memo.fetch(source)
        if source.is_a?(Array)
          source.each { |child| target << copy.call(child) }
        else
          source.each { |key, value| target[copy.call(key)] = copy.call(value) }
        end
      end
      root
    end

    def validate_parameters(levels)
      raise Error, "invalid parameters" unless levels.all?(Symbol)
      counts = levels.tally
      duplicate = levels.find { |name| counts[name] > 1 }
      return unless duplicate

      raise Error, "failed to add declaration to environment, duplicate universe level parameter: '#{Names.kernel_display(duplicate)}'"
    end

    def check_name(name)
      return unless @schemes.key?(name) || @types.each_key.any? { |key| key[1] == name }

      reject(:alreadyDeclared, "duplicate: #{name}", name: name)
    end

    def validate_level(level)
      names = Levels.params(level)
      unknown = names.find { |name| !@params.include?(name) } if @params
      raise Error, "invalid reference to undefined universe level parameter '#{Names.kernel_display(unknown)}'" if unknown
    end

    def lookup(key, body: false, infer_only: false)
      _, name, levels = key
      # 名前と宇宙引数の個数が決まるまで、安全性や個々の宇宙変数を調べない。
      scheme = @schemes[name]
      if scheme
        params, type, value = scheme
        unless params.size == levels.size
          return nil if body
          wrong_level_count(name, params.size, levels.size)
        end
      elsif !@types.key?(key)
        return nil if body
        other = @types.each_key.find { |term| term[1] == name }
        reject(:unknownConstant, "unknown: #{name}", name: name) unless other
        raise Error, "different fixed universe arguments for '#{name}'" if other.last.size == levels.size
        wrong_level_count(name, other.last.size, levels.size)
      else
        type, value = @types[key], @values[key]
      end

      check_access(name, body, infer_only)
      levels.each { |level| validate_level(level) } unless body || infer_only
      record_unfold(name) if body && value
      result = body ? value : type
      return result unless scheme && result && !params.empty?

      # キャッシュを使う場合も、上の安全性検査と展開回数の記録は毎回行う。
      if body && @comparisons
        @comparisons.unfolded_body(key) { Levels.replace(result, Levels.substitution(params, levels, @params)) }
      else
        Levels.replace(result, Levels.substitution(params, levels, @params))
      end
    end

    def wrong_level_count(name, expected, actual)
      raise Error, "incorrect number of universe levels parameters for '#{Names.kernel_display(name)}', " \
                   "##{expected} expected, ##{actual} provided"
    end

    def check_access(name, body, infer_only)
      restriction = @restrictions[name]
      # infer_constant は入力に書かれた定数を検査する。既存の型を比較するための
      # unfold_definition_core は本体を開くだけで、安全性を再検査しない。
      if restriction && !infer_only && !body && @safety != :unsafe && @safety != restriction
        if restriction == :unsafe
          raise Error, "invalid declaration, it uses unsafe declaration '#{Names.kernel_display(name)}'"
        end
        raise Error, "invalid declaration, safe declaration must not contain partial declaration '#{Names.kernel_display(name)}'"
      end
      if restriction && body && @remaining_delta && !@reducing
        raise Error, "recursive unfolding limit reached" if @remaining_delta.zero?
        @remaining_delta -= 1
      end
    end
  end
end
