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

    def format(error)
      details = error.details
      arguments = error.kernel_arguments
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

        "(kernel) declaration type mismatch, '#{name(decl.fetch(:name))}' has type#{indent(details.fetch(:actual))}" \
          "\nbut it is expected to have type#{indent(decl.fetch(:type))}"
      when :declHasMVars
        "(kernel) declaration has metavariables '#{name(details.fetch(:name))}'"
      when :declHasFVars
        "(kernel) declaration has free variables '#{name(details.fetch(:name))}', expression: #{indent(details.fetch(:term), scope)}"
      when :funExpected
        "(kernel) function expected#{indent(details.fetch(:application), scope)}"
      when :typeExpected
        "(kernel) type expected#{indent(details.fetch(:term), scope)}"
      when :letTypeMismatch
        "(kernel) let-declaration type mismatch '#{name(details.fetch(:name))}'"
      when :exprTypeMismatch
        "(kernel) type mismatch at#{indent(details.fetch(:term), scope)}"
      when :appTypeMismatch
        "(kernel) application type mismatch#{indent(details.fetch(:application), scope)}" \
          "\nargument has type#{indent(details.fetch(:actual), scope)}" \
          "\nbut function has type#{indent(details.fetch(:fun_type), scope)}"
      when :invalidProj
        "(kernel) invalid projection#{indent(details.fetch(:projection), scope)}"
      when :thmTypeIsNotProp
        "(kernel) type of theorem '#{name(details.fetch(:name))}' is not a proposition#{indent(details.fetch(:term), scope)}"
      when :deterministicTimeout then "(kernel) deterministic timeout"
      when :excessiveMemory then "(kernel) excessive memory consumption detected"
      when :deepRecursion then "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit"
      when :interrupted then "(kernel) interrupted"
      when :other then "(kernel) #{error.message}"
      else raise ArgumentError, "unknown kernel exception: #{error.kind}"
      end
    end

    def name(value) = Names.kernel_display(value)

    def indent(term, scope = nil)
      "\n  #{expression(term, scope)}"
    end

    def expression(term, scope = nil)
      return term.inspect unless term.is_a?(Array)

      case term
      in ["sort", 0] then "Prop"
      in ["sort", 1] then "Type"
      in ["sort", Integer => level] then "Type #{level - 1}"
      in ["sort", level] then "Sort #{level_text(level)}"
      in ["const", String => const_name, _levels] then name(const_name)
      in ["nat", Integer => value] then value.to_s
      in ["str", String => value] then value.inspect
      in ["fvar", _] then local_name(term, scope) || "_"
      in ["mvar", id] then "?#{name(id)}"
      in ["var", Integer => index] then local_index_name(index, scope) || "#{index}"
      in ["mdata", _, body] then expression(body, scope)
      in ["app", _, _] then application(term, scope)
      in ["proj", _, Integer => index, body] then "#{atomic(body, scope)}.#{index + 1}"
      in ["pi", domain, body, String => binder, _info]
        forall_expression(term, scope)
      in ["pi", domain, body]
        "#{atomic(domain, scope)} → #{expression(body, push_name(scope, nil))}"
      in ["lam", domain, body, String => binder, _info]
        "fun (#{binder} : #{expression(domain, scope)}) => #{expression(body, push_name(scope, binder))}"
      in ["lam", domain, body]
        "fun (_ : #{expression(domain, scope)}) => #{expression(body, push_name(scope, nil))}"
      in ["let", type, value, body, String => binder, *_]
        "let #{binder} : #{expression(type, scope)} := #{expression(value, scope)}; #{expression(body, push_name(scope, binder))}"
      in ["let", type, value, body]
        "let _ : #{expression(type, scope)} := #{expression(value, scope)}; #{expression(body, push_name(scope, nil))}"
      else term.inspect
      end
    end

    def application(term, scope)
      head, args = [], []
      node = term
      while node.is_a?(Array) && node.first == "app"
        args.unshift(node[2])
        node = node[1]
      end
      if node.is_a?(Array) && node[0] == "const" && node[1] == "Eq" && args.size == 3
        return "#{expression(args[1], scope)} = #{expression(args[2], scope)}"
      end
      fn = expression(node, scope)
      return "@#{fn} #{args.map { |arg| atomic(arg, scope) }.join(' ')}" if node.first == "nat"

      ([fn] + args.map { |arg| atomic(arg, scope) }).join(" ")
    end

    def forall_expression(term, scope)
      binders = []
      current_scope = scope
      current = term
      info = term.size > 4 ? term[4] : "default"
      while current.is_a?(Array) && current.first == "pi" && (current.size == 3 || current[4] == info)
        binder = current.size > 3 ? current[3] : "_"
        binders << "(#{binder} : #{expression(current[1], current_scope)})"
        current_scope = push_name(current_scope, binder == "_" ? nil : binder)
        current = current[2]
      end
      return "#{atomic(term[1], scope)} → #{expression(term[2], push_name(scope, nil))}" if binders.length == 1 && term[3] == "_"

      "∀ #{binders.join(' ')}, #{expression(current, current_scope)}"
    end

    def atomic(term, scope)
      return expression(term, scope) unless term.is_a?(Array)
      return "(#{expression(term, scope)})" if %w[app pi lam let].include?(term.first)

      expression(term, scope)
    end

    def level_text(level)
      case level
      in Symbol then level.to_s
      in [:succ, inner] then "#{level_text(inner)} + 1"
      in [:max, left, right] then "max #{level_text(left)} #{level_text(right)}"
      in [:imax, left, right] then "imax #{level_text(left)} #{level_text(right)}"
      else level.inspect
      end
    end

    def local_name(term, scope)
      entries = scope&.first
      entry = entries&.find { |candidate| candidate.variable == term }
      return name(entry.name) if entry&.name

      id = term[1]
      name(id) if id.is_a?(String) || id.is_a?(Symbol)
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
