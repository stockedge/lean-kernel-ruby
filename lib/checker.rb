# frozen_string_literal: true

require_relative "terms"
require_relative "expr_public"
require_relative "kernel_type_api"
require_relative "resources"
require_relative "context"
require_relative "binders"
require_relative "levels"
require_relative "environment"
require_relative "persistent_extension"
require_relative "declaration"
require_relative "trusted_import"
require_relative "inductive"
require_relative "recursor"
require_relative "nested"
require_relative "quotient"
require_relative "strings"
require_relative "nat_size"
require_relative "primitives"
require_relative "reduction"
require_relative "trace"

module MiniLean
  class Checker
    prepend Resources
    prepend UnfoldDiagnostics
    include Terms
    include ExprPublic
    include KernelTypeApi
    include Context
    include Diagnostics
    include Environment
    include Extensions
    include Declaration
    include TrustedImport
    include Inductive
    include Quotient
    include Strings
    include NatSize
    include Primitives
    include Reduction

    # 空の環境では Nat.add という名前だけを根拠に再帰規則を補わない。
    def initialize(lean_nat: true, nat_max_bytes: NatSize.configured_bytes, module_names: [], module_imports: {}, main_module: "[anonymous]", extensions: [])
      raise TypeError, "main module must be a name string" unless main_module.is_a?(String)

      register_extensions(extensions)
      @module_names = module_names.map { |name| name.dup.freeze }.freeze
      @module_imports = module_imports.to_h do |name, edges|
        rows = edges.map { |target, *flags| [target.dup.freeze, *flags].freeze }
        [name.dup.freeze, rows.freeze]
      end.freeze
      @main_module = main_module.dup.freeze
      @origins = {}
      @import_visibility = {}
      @exported_proofs = {}
      @public_types = {}
      @internal_types = {}
      @extra_origins = {}
      raise Error, "invalid Nat limit" unless nat_max_bytes.is_a?(Integer) && nat_max_bytes >= 0
      @nat_max_bytes = nat_max_bytes
      @lean_nat = lean_nat
      @restrictions = {}
      @safety = :safe
      @locals = {}
      @schemes = {}
      @params = []
      @recursors = {}
      @records = {}
      @projections = {}
      @containers = {}
      @types = {}
      @values = {}
      @hidden_values = {}
      @declaration_kinds = {}
      @declaration_groups = {}
      @family_details = {}
      @constant_infos = {}
      @priorities = {}
    end

    # 型と本体の検査が両方済むまで、名前を環境に加えない。
    def declare(name, type, value = nil, levels: [], opaque: false, hint: 0)
      closed_declaration!
      levels.each { |u| validate_level(u) }
      key = const(name, *levels)
      check_name(name)
      validate_closed(name, type)
      universe(type)
      unless value.nil?
        validate_closed(name, value)
        check(value, type, mismatch_kind: :declTypeMismatch)
      end
      register_hint(name, hint) if value && !opaque
      @types[key] = type
      @values[key] = value if value && !opaque
      remember_hidden(name, :opaque, value) if value && opaque
      key
    end

    def check(term, expected, context = [], mismatch_kind: :exprTypeMismatch, let_name: nil)
      with_comparisons do
        actual = infer(term, context)
        return true if equal_terms?(actual, expected, context)

        details = mismatch_kind == :letTypeMismatch ? { name: let_name } : {}
        mismatch(mismatch_kind, term, expected, actual, **details)
      end
    rescue Error => error
      error.capture_context(context, @locals)
      raise
    end

    def universe(type, context = [])
      with_comparisons do
        ensure_sort_level(infer(type, context), context, source: type)
      end
    rescue Error => error
      error.capture_context(context, @locals)
      raise
    end

    # Lean.Kernel.check は単独の式を調べるため、宣言の宇宙パラメータ一覧を持たない。
    def kernel_check(term, context = [])
      type = kernel_query(context) do
        with_comparisons do |cache|
          # 公式版は式全体の束縛を確認してから、個々の定数の型を調べる。
          reject(:other, LOOSE_VARIABLE, term: term) if cache.loose_variable?(term, context.size)
          infer(term, context)
        end
      end
      copy_expression(type, {}.compare_by_identity)
    end

    # C++ type_checker::infer は infer_type_core(infer_only := true) を使い、
    # 式の型を返すが式全体の型正しさは検査しない。適用引数・λ の引数型・let の
    # 値と宣言型の照合を省く一方、Π の Sort 検査や projection の整合性は調べる。
    def kernel_infer_type(term, context = [])
      type = kernel_query(context) do
        with_comparisons { known_type(term, context) }
      end
      copy_expression(type, {}.compare_by_identity)
    end

    # context[0] は直近の束縛。各型はその束縛を追加する直前の文脈で保存する。
    def infer(term, context = [])
      return infer_core(term, context) unless @comparisons && term.is_a?(Array)

      @comparisons.inferred_type(term, context) { infer_core(term, context) }
    rescue Error => error
      error.capture_context(context, @locals)
      raise
    end

    private

    def infer_core(term, context)
      case term
      in ["local", _] if @binder_types&.key?(term) then @binder_types.fetch(term)
      in ["fvar", _] then local_entry(term).first
      in ["mvar", _] then raise Error, "kernel type checker does not support meta variables"
      in ["mdata", _, _] | ["app", _, _] | ["let", _, _, _, *] then infer_chain(term, context)
      in ["sort", u]
        validate_level(u)
        sort(Levels.succ(u))
      in ["proj", _, _, _]
        with_comparisons { infer_chain(term, context) }
      # リテラルの型名はカーネルが知っている。型名そのものの検査は別の操作。
      in ["str", String => text]
        # JSON などから式を直接組み立てた場合も、文字単位で展開できることを確認する。
        unless text.ascii_only? || (text.encoding == Encoding::UTF_8 && text.valid_encoding?)
          raise Error, "expected a UTF-8 literal, use string(text) to convert Ruby strings"
        end
        const("String")
      in ["nat", Integer => n] if n >= 0
        check_nat_bytes(nat_bytes(n))
        const("Nat")
      in ["const", String, Array]
        lookup(term)
      in ["var", Integer => i] if i >= 0 && i < context.size
        entry = context[i]
        type = entry.is_a?(LocalDefinition) || entry.is_a?(LocalAssumption) ? entry.type : entry
        shift(type, i + 1)
      in ["pi" | "lam", _, _, *]
        infer_chain(term, context)
      else
        raise Error, "invalid term: #{term_preview(term)}"
      end
    end

    # 同じ種類の連続する束縛は一段として扱う。Π では宇宙、λ では元の束縛を保存する。
    BinderGroup = Struct.new(:root, :outer, :parts)

    def validate_binder(term)
      return if term.size == 3 || (term.size == 5 && Terms.binder_name?(term[3]) && BINDER_INFO.include?(term[4]))
      raise Error, "invalid binder"
    end

    def extend_binder(context, term)
      domain = term[1]
      entry = term.size == 3 ? domain : LocalAssumption.new(domain, term[3], term[4]).freeze
      @comparisons ? @comparisons.extend_context(context, entry) : [entry, *context]
    end

    # Sort なら簡約は不要。source は型検査のどの式を報告するかを指定する。
    def ensure_sort_level(type, context, source: type)
      type = whnf(type, context) unless type.first == "sort"
      reject(:typeExpected, "expected a type: #{term_preview(source)}", term: source) unless type.first == "sort"
      type.last
    end

    def close_binders(group, body, actual, context)
      if group.root.first == "pi"
        result = ensure_sort_level(actual, context, source: body)
        group.parts.reverse_each { |u| result = Levels.imax(u, result) }
        sort(result)
      else
        result = cheap_beta(actual)
        group.parts.reverse_each { |binder| result = ["pi", binder[1], result, *binder.drop(3)] }
        result
      end
    end

    # eagerReduce α x の型を期待する型と比べる間だけ、開いた式も先に計算する。
    def argument_matches?(value, actual, domain, context)
      previous = @eager_reduce
      if value in ["app", ["app", ["const", "eagerReduce", _], _], _]
        @eager_reduce = true
      end
      equal_terms?(actual, domain, context)
    ensure
      @eager_reduce = previous
    end

    # 適用・射影・注釈・let が交互に現れても、子の検査後に行う処理を同じ配列に積む。
    def infer_chain(child, context, infer_only: false)
      initial = @budget&.depth
      pending = []
      actual = nil
      loop do
        until actual
          case child
          in ["pi" | "lam", _, _, *]
            group = BinderGroup.new(child, context, [])
            if infer_only && child.first == "lam"
              # 検査済みの λ は引数型の再検査を省き、本体の型だけを求める。
              while child in ["lam", _, _, *]
                validate_binder(child)
                group.parts << child
                context = extend_binder(context, child)
                child = child[2]
              end
              pending << [:binder_body, child, group]
            else
              validate_binder(child)
              pending << [:domain, child, group]
              child = child[1]
            end
          in ["app", _, _] if infer_only
            # 検査済みなら関数の型だけを求め、引数をまとめて代入できる。
            head, args = spine(child)
            pending << [:instantiate, child, args]
            child = head
          in ["app", fn, _]
            pending << [:function, child]
            child = fn
          in ["proj", _, _, value]
            pending << [:projection, child]
            child = value
          in ["let", _, _, _, *]
            group = BinderGroup.new(child, context, [])
            child, context = open_definitions(child, context, group, pending, infer_only)
          in ["mdata", _, body]
            pending << [:metadata, child]
            child = body
          else
            actual = infer_only ? known_type(child, context) : infer(child, context)
            break
          end
          actual = cached_child_type(child, context, infer_only)
        end

        action, term, data = pending.pop
        @budget&.restore(initial + pending.size)
        case action
        when :domain
          # 引数の型を確認してから局所変数を追加する。後続の引数はこの変数を参照できる。
          level = ensure_sort_level(actual, context, source: term[1])
          data.parts << (term.first == "pi" ? level : term)
          context = extend_binder(context, term)
          child = term[2]
          if child.first == term.first && child.size >= 3
            validate_binder(child)
            pending << [:domain, child, data]
            child = child[1]
          else
            pending << [:binder_body, child, data]
          end
          actual = cached_child_type(child, context, infer_only)
          next
        when :binder_body
          actual = close_binders(data, term, actual, context)
          term, context = data.root, data.outer
        when :function
          type = actual.first == "pi" ? actual : whnf(actual, context)
          unless type.first == "pi"
            reject(:funExpected, "expected a function", term: term[1], application: term)
          end
          pending << [:argument, term, type]
          child = term[2]
          actual = cached_child_type(child, context, infer_only)
          next
        when :argument
          actual = application_result(term, data, actual, context)
        when :instantiate
          actual = known_application_result(term, data, actual, context)
        when :projection
          _, name, index, value = term
          actual = with_comparisons do
            projected_field_type(name, index, value, whnf(actual, context), context)
          end
        when :let_type
          ensure_sort_level(actual, context, source: term[1])
          pending << [:let_value, term, data]
          child = term[2]
          actual = cached_child_type(child, context, infer_only)
          next
        when :let_value
          _, type, value, body, name = term
          unless equal_terms?(actual, type, context)
            mismatch(:letTypeMismatch, value, type, actual, name: name)
          end
          context = extend_definition(term, context, data)
          child, context = open_definitions(body, context, data, pending, infer_only)
          actual = cached_child_type(child, context, infer_only)
          next
        when :close_lets
          actual = close_definitions(data.parts, cheap_beta(actual))
          context = data.outer
        when :metadata
          # 注釈の型は中身の型と同じ。下のキャッシュ登録だけを行う。
        end
        return actual if pending.empty?

        @comparisons&.remember_type(term, context, actual, infer_only: infer_only)
      end
    rescue Error => error
      error.capture_context(context, @locals)
      raise
    ensure
      @budget&.restore(initial)
    end

    def cached_child_type(child, context, infer_only)
      # ループで処理する子だけ、infer の代わりにここで深さと計算量を確認する。
      return unless child in ["app", _, _] | ["proj", _, _, _] | ["mdata", _, _] |
                             ["let", _, _, _, *] | ["pi" | "lam", _, _, *]
      @budget&.enter
      @comparisons&.cached_type(child, context, infer_only: infer_only)
    end

    def application_result(application, function_type, actual, context)
      _, domain, result = function_type
      value = application[2]
      unless argument_matches?(value, actual, domain, context)
        mismatch(:appTypeMismatch, value, domain, actual, application: application, fun_type: function_type)
      end
      substitute(result, value)
    end
  end
end

require_relative "learning_trace"
MiniLean::Checker.prepend(MiniLean::LearningTraceHooks)
