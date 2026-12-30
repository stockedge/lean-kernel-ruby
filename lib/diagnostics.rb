# frozen_string_literal: true

require_relative "names"

module MiniLean
  class Error < StandardError
    attr_reader :kind, :details, :context, :locals
    attr_reader :environment, :declaration

    # 仮登録を取り消す前の環境を優先する。外側の救済処理では上書きしない。
    def capture_environment(checker)
      @environment ||= checker.dup unless %i[other deterministicTimeout excessiveMemory deepRecursion interrupted].include?(kind)
    end

    def capture_declaration(kind, data)
      @declaration = data.merge(kind: kind).freeze if @kind == :declTypeMismatch
    end

    # 失敗時にも fun_type や actual から登録済みの型を書き換えられないようにする。
    def detach_details
      @details = yield @details
      @scope = nil
    end

    # 外側の infer に戻っても、失敗した最も内側の束縛を残す。
    # 項は共有し、スコープを抜けると変化する入れ物だけを複製する。
    def capture_context(context, locals)
      return if @context

      @context = context.dup.freeze
      @locals = locals.transform_values { |entry| entry.dup.freeze }.freeze
    end

    def scope
      @scope ||= Context::DiagnosticScope.new(context, locals, details) if context
    end

    # Lean.Kernel.Exception の各コンストラクタと同じ順で引数を返す。
    # 局所文脈を伴う式には、その文脈と同じ自由変数を使う。
    def kernel_arguments
      case kind
      when :other then [message]
      when :deterministicTimeout, :excessiveMemory, :deepRecursion, :interrupted then []
      when :unknownConstant, :alreadyDeclared then [environment, details.fetch(:name)]
      when :declTypeMismatch then [environment, declaration, details.fetch(:actual)]
      when :declHasMVars, :declHasFVars, :thmTypeIsNotProp
        [environment, details.fetch(:name), details.fetch(:term)]
      else
        fields = case kind
                 when :funExpected then [:application]
                 when :typeExpected then [:term]
                 when :letTypeMismatch then %i[name actual expected]
                 when :exprTypeMismatch then %i[term expected]
                 when :appTypeMismatch then %i[application fun_type actual]
                 when :invalidProj then [:projection]
                 else raise ArgumentError, "unknown kernel exception: #{kind}"
                 end
        [environment, scope.entries, *scope.details.fetch_values(*fields)]
      end
    end

    # 既存の message はRuby独自の短い説明として保ち、公式 Lean の表示は別に取得する。
    def official_message
      KernelDiagnosticFormatter.format(self)
    end

    def initialize(message = nil, kind: :other, **details)
      @kind = kind
      @details = details
      super(message)
    end
  end

  # Lean.Message の Kernel.Exception.toMessageData に対応する教育用表示。
  # 詳細値は引き続き details/kernel_arguments に保持し、表示時にだけ整形する。
  module KernelDiagnosticFormatter
    module_function

    # Lean 4.37.1 の標準 Lean parser が登録する識別子形 token。
    # Name.toStringWithToken は式中の FVar 名が token と衝突するときだけ末尾成分を囲む。
    FVAR_TOKENS = %w[
      _ mut mutual match matches match_expr macro macro_rules max_prec meta mod_cast monotonicity_by m!
      end example export extends exists elab elab_rules else eval_prio eval_prec continue coinductive
      coinductive_fixpoint class calc catch cbv_eval cbv_simproc cbv_simproc_decl idbg in inductive
      inductive_fixpoint instance infix infixr infixl inferInstanceAs initialize init_grind_norm init_quot
      include include_str if import try trailing_parser tactic_tag tactic_alt tactic_name tactic_extension
      termination_by termination_by? theorem then throwError throwErrorAt throwNamedError throwNamedErrorAt
      bif binder_predicate by by? by_elab break builtin_grind_propagator builtin_initialize builtin_simproc
      builtin_simproc_decl builtin_dsimproc builtin_dsimproc_decl builtin_cbv_simproc builtin_cbv_simproc_decl
      Type StateRefT Sort Prop suffices sorry show show_term show_term_elab structure scoped
      set_library_suggestions set_option section seal syntax s! simproc simproc_decl for forall from fun
      finally f! with without_expected_type with_weak_namespace with_annotate_term where while nat_lit
      namespace nofun nomatch no_index nonrec noncomputable notation norm_cast_add_elim panic! partial
      partial_fixpoint protected println! private prefix public postfix logNamedWarning logNamedWarningAt
      logNamedError logNamedErrorAt local let letI let_fun let_delayed let_tmp let_expr leading_parser hiding
      have haveI dbg_trace def declare_uint_theorems declare_simp_like_tactic declare_syntax_cat
      declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_int_theorems
      declare_decidable_int_quantifiers declare_decidable_uint_quantifiers decreasing_by debug_assert! deriving deprecated_module deprecated_syntax
      do docs_to_verso dsimproc dsimproc_decl using using! unseal unsafe unreachable! unlock_limits unless
      until universe unif_hint repeat return recommended_spelling recall recall? renaming
      register_error_explanation register_try?_tactic register_tactic_tag register_sym_dsimp register_sym_simp
      register_builtin_option register_option run_elab run_cmd run_meta variable abbrev assert_not_imported
      assert_not_exists assert! axiom at attribute add_decl_doc omit open opaque grind_annotated grind_propagator
      grind_pattern generalizing
    ].freeze

    def format(error)
      details = error.details
      arguments = error.kernel_arguments
      environment = error.environment
      scoped = %i[funExpected typeExpected letTypeMismatch exprTypeMismatch appTypeMismatch invalidProj].include?(error.kind)
      scope = scoped ? [arguments.fetch(1), []] : nil
      if scoped
        case error.kind
        when :funExpected then details = details.merge(application: arguments.fetch(2))
        when :typeExpected then details = details.merge(term: arguments.fetch(2))
        when :letTypeMismatch
          details = details.merge(name: arguments.fetch(2), actual: arguments.fetch(3), expected: arguments.fetch(4))
        when :exprTypeMismatch
          details = details.merge(term: arguments.fetch(2), expected: arguments.fetch(3))
        when :appTypeMismatch
          details = details.merge(application: arguments.fetch(2), fun_type: arguments.fetch(3), actual: arguments.fetch(4))
        when :invalidProj then details = details.merge(projection: arguments.fetch(2))
        end
      end
      case error.kind
      when :unknownConstant
        "(kernel) unknown constant '#{name(details.fetch(:name))}'"
      when :alreadyDeclared
        "(kernel) constant has already been declared '#{name(details.fetch(:name))}'"
      when :declTypeMismatch
        decl = error.declaration || {}
        return "(kernel) declaration type mismatch" unless %i[definition theorem].include?(decl[:kind])

        "(kernel) declaration type mismatch, '#{name(decl.fetch(:name))}' has type#{indent(details.fetch(:actual), nil, environment)}" \
          "\nbut it is expected to have type#{indent(decl.fetch(:type), nil, environment)}"
      when :declHasMVars
        "(kernel) declaration has metavariables '#{name(details.fetch(:name))}'"
      when :declHasFVars
        "(kernel) declaration has free variables '#{name(details.fetch(:name))}', expression: #{indent(details.fetch(:term), scope, environment)}"
      when :funExpected
        "(kernel) function expected#{indent(details.fetch(:application), scope, environment)}"
      when :typeExpected
        "(kernel) type expected#{indent(details.fetch(:term), scope, environment)}"
      when :letTypeMismatch
        "(kernel) let-declaration type mismatch '#{name(details.fetch(:name))}'"
      when :exprTypeMismatch
        "(kernel) type mismatch at#{indent(details.fetch(:term), scope, environment)}"
      when :appTypeMismatch
        "(kernel) application type mismatch#{indent(details.fetch(:application), scope, environment)}" \
          "\nargument has type#{indent(details.fetch(:actual), scope, environment)}" \
          "\nbut function has type#{indent(details.fetch(:fun_type), scope, environment)}"
      when :invalidProj
        "(kernel) invalid projection#{indent(details.fetch(:projection), scope, environment)}"
      when :thmTypeIsNotProp
        "(kernel) type of theorem '#{name(details.fetch(:name))}' is not a proposition#{indent(details.fetch(:term), scope, environment)}"
      when :deterministicTimeout then "(kernel) deterministic timeout"
      when :excessiveMemory then "(kernel) excessive memory consumption detected"
      when :deepRecursion then "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit"
      when :interrupted then "(kernel) interrupted"
      when :other then "(kernel) #{error.message}"
      else raise ArgumentError, "unknown kernel exception: #{error.kind}"
      end
    end

    # Lean の `Name.toString` に合わせ、構文で再利用できない成分を «…» で囲む。
    # 環境内部の名前表現は変えず、メッセージを作るときだけ表示用に変換する。
    def name(value, force: false, token_aware: false)
      text = value.to_s
      return text if text == "[anonymous]"

      parts = Names.components(text)
      root = parts.first
      escape = text != "_" && !(root.is_a?(String) && (root.start_with?("#") || root.start_with?("?")))
      force_last = token_aware && escape && FVAR_TOKENS.include?(parts.map(&:to_s).join("."))
      parts.each_with_index.map do |part, index|
        if part.is_a?(Integer)
          part.to_s
        else
          string_name_part(part.to_s, force: force || (force_last && index == parts.length - 1), escape: escape)
        end
      end.join(".")
    end

    def string_name_part(part, force: false, escape: true)
      return "«»" if part.empty?
      return part unless escape
      return part if part.include?("»") || (!force && identifier_part?(part))

      "«#{part}»"
    end

    def identifier_part?(part)
      chars = part.each_codepoint.to_a
      return false if chars.empty? || !identifier_first?(chars.first)

      chars.drop(1).all? { |codepoint| identifier_rest?(codepoint) }
    end

    def identifier_first?(codepoint)
      ascii_alpha?(codepoint) || codepoint == 0x5f || letter_like?(codepoint)
    end

    def identifier_rest?(codepoint)
      ascii_alpha?(codepoint) || codepoint.between?(0x30, 0x39) ||
        [0x5f, 0x27, 0x21, 0x3f].include?(codepoint) || letter_like?(codepoint) ||
        codepoint.between?(0x2080, 0x2089) || codepoint.between?(0x2090, 0x209c) ||
        codepoint.between?(0x1d62, 0x1d6a) || codepoint == 0x2c7c
    end

    def ascii_alpha?(codepoint)
      codepoint.between?(0x41, 0x5a) || codepoint.between?(0x61, 0x7a)
    end

    def letter_like?(codepoint)
      (codepoint.between?(0x3b1, 0x3c9) && codepoint != 0x3bb) ||
        (codepoint.between?(0x391, 0x3a9) && ![0x3a0, 0x3a3].include?(codepoint)) ||
        codepoint.between?(0x3ca, 0x3fb) || codepoint.between?(0x1f00, 0x1ffe) ||
        codepoint.between?(0x2100, 0x214f) || codepoint.between?(0x1d49c, 0x1d59f) ||
        (codepoint.between?(0x00c0, 0x00ff) && ![0x00d7, 0x00f7].include?(codepoint)) ||
        codepoint.between?(0x0100, 0x017f)
    end

    def indent(term, scope = nil, environment = nil)
      "\n  #{expression(term, scope, environment)}"
    end

    def expression(term, scope = nil, environment = nil)
      return term.inspect unless term.is_a?(Array)

      case term
      in ["sort", 0] then "Prop"
      in ["sort", 1] then "Type"
      in ["sort", Integer => level] then "Type #{level - 1}"
      in ["sort", level] then "Sort #{sort_level_text(level)}"
      in ["const", String => const_name, _levels] then name(const_name)
      in ["nat", Integer => value] then value.to_s
      in ["str", String => value] then value.inspect
      in ["fvar", _] then local_name(term, scope) || "_"
      in ["mvar", id] then "?#{name(id)}"
      in ["var", Integer => index] then local_index_name(index, scope) || "#{index}"
      in ["mdata", _, body] then expression(body, scope, environment)
      in ["app", _, _] then application(term, scope, environment)
      in ["proj", _, Integer => index, body] then "#{atomic(body, scope, environment)}.#{index + 1}"
      in ["pi", domain, body, String => binder, _info]
        forall_expression(term, scope, environment)
      in ["pi", _, _]
        forall_expression(term, scope, environment)
      in ["lam", domain, body, String => binder, info]
        "fun #{binder_text(binder, info, domain, scope, environment)} => #{expression(body, push_name(scope, binder), environment)}"
      in ["lam", domain, body]
        "fun #{binder_text("_", "default", domain, scope, environment)} => #{expression(body, push_name(scope, "_"), environment)}"
      in ["let", type, value, body, String => binder, *_]
        "let #{binder} : #{expression(type, scope, environment)} := #{expression(value, scope, environment)}; #{expression(body, push_name(scope, binder), environment)}"
      in ["let", type, value, body]
        "let _ : #{expression(type, scope, environment)} := #{expression(value, scope, environment)}; #{expression(body, push_name(scope, "_"), environment)}"
      else term.inspect
      end
    end

    def application(term, scope, environment = nil)
      head, args = [], []
      node = term
      while node.is_a?(Array) && node.first == "app"
        args.unshift(node[2])
        node = node[1]
      end
      if node.is_a?(Array) && node[0] == "const" && node[1] == "Eq" && args.size == 3
        return "#{expression(args[1], scope, environment)} = #{expression(args[2], scope, environment)}"
      end
      fn = case node
           in ["lam", domain, body, String => binder, info]
             "(@fun #{lambda_binder_text(binder, info, domain, scope, environment)} => #{expression(body, push_name(scope, binder), environment)})"
           in ["lam", _domain, body]
             "(@fun _ => #{expression(body, push_name(scope, "_"), environment)})"
           in ["let", _type, value, body, String => binder, *_]
             "@(let #{binder} := #{expression(value, scope, environment)};\n      #{expression(body, push_name(scope, binder), environment)})"
           in ["let", _type, value, body]
             "@(let _ := #{expression(value, scope, environment)};\n      #{expression(body, push_name(scope, "_"), environment)})"
           else expression(node, scope, environment)
           end
      return "@#{fn} #{args.map { |arg| atomic(arg, scope, environment) }.join(' ')}" if node.first == "nat"

      rendered = ([fn] + args.map { |arg| atomic(arg, scope, environment) }).join(" ")
      return "#{fn}\n    #{args.map { |arg| atomic(arg, scope, environment) }.join("\n    ")}" if node.first == "let"

      rendered
    end

    def forall_expression(term, scope, environment = nil)
      binders = []
      current_scope = scope
      local_context = []
      current = term
      while current.is_a?(Array) && current.first == "pi"
        binder = current.size > 3 ? current[3] : "_"
        current_info = current.size > 4 ? current[4] : "default"
        binders << binder_text(binder, current_info, current[1], current_scope, environment)
        local_context.unshift(Context::LocalAssumption.new(current[1], binder, current_info))
        current_scope = push_name(current_scope, binder)
        current = current[2]
      end

      unless proposition_term?(current, environment, local_context)
        parts = []
        current_scope = scope
        current = term
        while current.is_a?(Array) && current.first == "pi"
          binder = current.size > 3 ? current[3] : "_"
          info = current.size > 4 ? current[4] : "default"
          uses_binder = uses_bvar?(current[2])
          piece = if info == "default" && !uses_binder
                    atomic(current[1], current_scope, environment)
                  else
                    binder_text(binder, info, current[1], current_scope, environment)
                  end
          parts << piece
          current_scope = push_name(current_scope, binder)
          current = current[2]
        end
        return "#{parts.join(' → ')} → #{expression(current, current_scope, environment)}"
      end
      "∀ #{binders.join(' ')}, #{expression(current, current_scope, environment)}"
    end

    def binder_text(binder, info, domain, scope, environment = nil)
      label = binder == "_" ? "_" : name(binder)
      contents = "#{label} : #{expression(domain, scope, environment)}"
      case info
      when "implicit" then "{#{contents}}"
      when "strictImplicit" then "⦃#{contents}⦄"
      when "instImplicit" then "[#{contents}]"
      else "(#{contents})"
      end
    end

    def lambda_binder_text(binder, info, domain, scope, environment = nil)
      label = binder == "_" ? "_" : name(binder)
      case info
      when "implicit" then "{#{label}}"
      when "strictImplicit" then "⦃#{label}⦄"
      when "instImplicit" then "[#{expression(domain, scope, environment)}]"
      else label
      end
    end

    def proposition_term?(term, environment = nil, context = [])
      if environment
        branch = environment.dup
        begin
          type = branch.with_limits(counter: Budget::Counter.new(0)) do
            branch.kernel_infer_type(term, context)
          end
          return type == ["sort", 0]
        rescue Error
          # 壊れた項や不完全な環境では、下の構造的な既知述語を使う。
        end
      end
      return false unless term.is_a?(Array)
      return proposition_term?(term.last, nil, context) if term.first == "mdata"
      return proposition_term?(term[2], nil, context) if term.first == "pi" && term.size >= 3
      return %w[True False].include?(term[1]) if term.first == "const"
      return false unless term.first == "app"

      node = term
      node = node[1] while node.is_a?(Array) && node.first == "app"
      node.is_a?(Array) && node.first == "const" && %w[Eq True False And Or Not Iff Exists].include?(node[1])
    end

    def uses_bvar?(term, index = 0)
      return false unless term.is_a?(Array)

      case term
      in ["var", Integer => actual]
        actual == index
      in ["app", fn, arg]
        uses_bvar?(fn, index) || uses_bvar?(arg, index)
      in ["mdata", _, body]
        uses_bvar?(body, index)
      in ["proj", _, _, body]
        uses_bvar?(body, index)
      in ["lam" | "pi", domain, body, *_]
        uses_bvar?(domain, index) || uses_bvar?(body, index + 1)
      in ["let", type, value, body, *_]
        uses_bvar?(type, index) || uses_bvar?(value, index) || uses_bvar?(body, index + 1)
      else
        false
      end
    end

    def sort_level_text(level)
      text = level_text(level)
      compound_level?(level, :max, :imax) ? "(#{text})" : text
    end

    def atomic(term, scope, environment = nil)
      return expression(term, scope, environment) unless term.is_a?(Array)
      return "(#{expression(term, scope, environment)})" if %w[app pi lam let].include?(term.first)

      expression(term, scope, environment)
    end

    def level_text(level)
      case level
      in MiniLean::Levels::Parameter => parameter then name(parameter.name)
      in Symbol then level.to_s
      in [:succ, inner] then "#{level_argument(inner)} + 1"
      in [:max, left, right] then "max #{level_argument(left)} #{level_argument(right)}"
      in [:imax, left, right] then "imax #{level_argument(left)} #{level_argument(right)}"
      else level.inspect
      end
    end

    def level_argument(level)
      text = level_text(level)
      compound_level?(level, :max, :imax, :succ) ? "(#{text})" : text
    end

    def compound_level?(level, *tags)
      level.is_a?(Array) && tags.include?(level.first)
    end

    def local_name(term, scope)
      entries = scope&.first
      entry = entries&.find { |candidate| candidate.variable == term }
      return name(entry.name) if entry&.name

      id = term[1]
      name(id, token_aware: true) if id.is_a?(String) || id.is_a?(Symbol)
    end

    def local_index_name(index, scope)
      return unless scope && index >= 0
      names = scope[1]
      return name(names.reverse[index]) if names.length > index && names.reverse[index]
      entry = scope[0].reverse[index]
      entry&.name&.then { |value| name(value) }
    end

    def push_name(scope, binder)
      entries = scope ? scope[0] : []
      names = scope ? scope[1] : []
      [entries, [*names, binder]]
    end
  end

  # 宣言の検査中だけ展開回数を集める。入れ子の登録は外側の集計に含める。
  module UnfoldDiagnostics
    Snapshot = Data.define(:enabled, :unfold_counter) do
      def record_unfold(name)
        return self unless enabled
        count = unfold_counter.fetch(name, 0) + 1
        with(unfold_counter: unfold_counter.merge(name => count).freeze)
      end
    end

    # 公式の enableDiag と resetDiag は元の環境を変えず、新しい環境を返す。
    def enable_diag(flag = true)
      extend_environment { |branch| branch.enable_diagnostics(flag) }
    end

    def reset_diag
      extend_environment(&:reset_diagnostics)
    end

    def get_diagnostics
      Snapshot.new(diagnostics_enabled?, unfold_counts.freeze)
    end

    # 診断情報だけを差し替えた環境を返す。宣言の集合は元の環境のものを保つ。
    def set_diagnostics(snapshot)
      extend_environment { |branch| branch.send(:restore_diagnostics, snapshot) }
    end

    def diagnostics_enabled? = !!@diagnostics_enabled
    def enable_diagnostics(flag = true) = @diagnostics_enabled = flag
    def unfold_counts = (@unfold_counts || {}).dup
    def reset_diagnostics = @unfold_counts = {}.freeze

    def declare(...) = collect_unfolds { super }
    def polymorphic(...) = collect_unfolds { super }
    def theorem(...) = collect_unfolds { super }
    def mutual(...) = collect_unfolds { super }
    def inductive(...) = collect_unfolds { super }
    def install_quotient(...) = collect_unfolds { super }

    private

    def restore_diagnostics(snapshot)
      @diagnostics_enabled = snapshot.enabled
      @unfold_counts = snapshot.unfold_counter.dup.freeze
    end

    def collect_unfolds
      return yield unless diagnostics_enabled? && !@pending_counts

      begin
        @pending_counts = unfold_counts
        result = yield
        @unfold_counts = @pending_counts.freeze
        result
      ensure
        @pending_counts = nil
      end
    end

    def record_unfold(name)
      return unless @pending_counts
      @pending_counts[name] = @pending_counts.fetch(name, 0) + 1
    end
  end

  module Diagnostics
    LOOSE_VARIABLE = "type checker does not support loose bound variables, " \
                     "replace them with free variables before invoking it"

    private

    # 単独の式を扱う三つの入口だけで、外へ伝わる例外に環境を添える。
    def kernel_query(context, &query)
      with_kernel_arithmetic do
        return with_levels(nil, &query) if @budget

        with_limits(counter: Budget.kernel_counter) { with_levels(nil, &query) }
      end
    rescue Error => error
      error.capture_context(context, @locals)
      error.capture_environment(self)
      error.detach_details { |fields| copy_expression(fields, {}.compare_by_identity) }
      raise
    end

    def reject(kind, message, **details)
      raise Error.new(message, kind: kind, **details)
    end

    # 例外の詳細には式全体を残す。表示だけは深い配列や共有された木の展開を制限する。
    def term_preview(term)
      remaining = 128
      render = lambda do |node, depth|
        return "…" if depth.zero? || remaining.zero?
        remaining -= 1
        return node.inspect unless node.is_a?(Array)

        parts = []
        node.each do |item|
          if remaining.zero?
            parts << "…"
            break
          end
          parts << render.call(item, depth - 1)
        end
        "[#{parts.join(', ')}]"
      end
      render.call(term, 16)
    end

    def mismatch(kind, term, expected, actual, **details)
      reject(kind, "expected #{term_preview(expected)}, inferred #{term_preview(actual)}",
             term: term, expected: expected, actual: actual, **details)
    end

    # 宣言に残った変数を検査する。深い項でも Ruby のスタックは使わない。
    # 自由変数を先に見つけても、未解決変数の有無を最後まで調べる。
    def validate_closed(name, term, inductive: false)
      stack = [[term, 0]]
      shallowest = {}.compare_by_identity
      free = loose = false
      reserved = false
      until stack.empty?
        node, depth = stack.pop
        # より浅い位置で検査済みなら、ここで新たに束縛から外れる変数はない。
        next if shallowest.key?(node) && shallowest[node] <= depth
        shallowest[node] = depth
        if inductive && (node.first == "const" || node.first == "proj")
          reference = node[1]
          reserved ||= Names.first_component(reference) == "_nested"
        end
        case node
        in ["sort", level] if Levels.has_mvar?(level)
          reject(:declHasMVars, "metavariable in #{name}", name: name, term: term)
        in ["const", _, levels] if levels.any? { |level| Levels.has_mvar?(level) }
          reject(:declHasMVars, "metavariable in #{name}", name: name, term: term)
        in ["mvar", _]
          reject(:declHasMVars, "metavariable in #{name}", name: name, term: term)
        in ["fvar", _] then free = true
        in ["var", Integer => i] then loose ||= i.negative? || i >= depth
        in ["app", f, x]
          stack << [x, depth] << [f, depth]
        in ["lam" | "pi", type, body, *]
          stack << [body, depth + 1] << [type, depth]
        in ["let", type, value, body, *]
          stack << [body, depth + 1] << [value, depth] << [type, depth]
        in ["proj", _, _, body]
          stack << [body, depth]
        in ["mdata", _, body]
          stack << [body, depth]
        else next
        end
      end
      reject(:declHasFVars, "free variable in #{name}", name: name, term: term) if free
      reject(:other, LOOSE_VARIABLE, name: name, term: term) if loose
      if reserved
        reject(:other, "invalid declaration '#{Names.kernel_display(name)}', it uses the reserved prefix '_nested'", name: name, term: term)
      end
    end
  end
end
