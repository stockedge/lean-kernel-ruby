# frozen_string_literal: true

require_relative "terms"
require_relative "resources"
require_relative "context"
require_relative "binders"
require_relative "levels"
require_relative "environment"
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

module MiniLean
  class Checker
    prepend Resources
    prepend UnfoldDiagnostics
    include Terms
    include Context
    include Diagnostics
    include Environment
    include Declaration
    include TrustedImport
    include Inductive
    include Quotient
    include Strings
    include NatSize
    include Primitives
    include Reduction

    def initialize(lean_nat: false, nat_max_bytes: NatSize.configured_bytes, module_names: [])
      @module_names = module_names.map { |name| name.dup.freeze }.freeze
      @origins = {}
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
        # ensure_sort_core は既に Sort なら簡約器に入らない。
        inferred = infer(type, context)
        case inferred.first == "sort" ? inferred : whnf(inferred, context)
        in ["sort", u] then u
        else reject(:typeExpected, "expected a type: #{term_preview(type)}", term: type)
        end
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

    # context[0] は直近の束縛。各型はその束縛を追加する直前の文脈で保存する。
    def infer(term, context = [])
      return infer_core(term, context) unless @comparisons && term.is_a?(Array)

      @comparisons.inferred_type(term, context) { infer_core(term, context) }
    rescue Error => error
      error.capture_context(context, @locals)
      raise
    end

    private

    # 注釈の列を反復で降り、型が確定してから途中の各式にも記録する。
    def infer_metadata(body, context, infer_only: false)
      depth = @budget&.depth
      pending = []
      while body in ["mdata", _, _]
        @budget&.enter
        cached = @comparisons&.cached_type(body, context, infer_only: infer_only)
        break if cached
        pending << body
        body = body[2]
      end
      result = cached || (infer_only ? known_type(body, context) : infer(body, context))
      pending.reverse_each do |node|
        @comparisons&.remember_type(node, context, result, infer_only: infer_only)
      end
      result
    ensure
      @budget.restore(depth) if depth
    end

    def infer_core(term, context)
      case term
      in ["local", _] if @binder_types&.key?(term) then @binder_types.fetch(term)
      in ["fvar", _] then local_entry(term).first
      in ["mvar", _] then raise Error, "kernel type checker does not support meta variables"
      in ["mdata", _, body] then infer_metadata(body, context)
      in ["sort", u]
        validate_level(u)
        sort(Levels.succ(u))
      in ["proj", _, _, _]
        projection_type(term, context)
      # リテラルの型名はカーネルが知っている。型名そのものの検査は別の操作。
      in ["str", String] then const("String")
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
        infer_binders(term, context)
      in ["app", _, _]
        infer_application(term, context)
      in ["let", _, _, _, *]
        infer_let(term, context)
      else
        raise Error, "invalid term: #{term_preview(term)}"
      end
    end

    # 各引数の型は、その引数自身がまだ見えない文脈で検査する。
    def infer_binders(term, context, infer_only: false)
      tag = term.first
      pending = []
      while term in [^tag, _, _, *]
        unless term.size == 3 || (term.size == 5 && term[3].is_a?(String) && BINDER_INFO.include?(term[4]))
          raise Error, "invalid binder"
        end
        _, domain, body = term
        # 検査済みの λ は引数型をそのまま使える。Π は宇宙を計算するために型が必要。
        if tag == "pi"
          pending << (infer_only ? known_sort(domain, context) : universe(domain, context))
        else
          universe(domain, context) unless infer_only
          pending << term
        end
        entry = term.size == 3 ? domain : LocalAssumption.new(domain, term[3], term[4]).freeze
        context = @comparisons ? @comparisons.extend_context(context, entry) : [entry, *context]
        term = body
      end

      if tag == "pi"
        result = infer_only ? known_sort(term, context) : universe(term, context)
        pending.reverse_each { |u| result = Levels.imax(u, result) }
        sort(result)
      else
        result = cheap_beta(infer_only ? known_type(term, context) : infer(term, context))
        pending.reverse_each { |binder| result = ["pi", binder[1], result, *binder.drop(3)] }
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

    # ((f x) y) も f (g x) も、Ruby の呼び出しを増やさず左から検査する。
    # 待っている処理は「関数の型を確認」「引数を照合」「射影の型を取得」の三つ。
    def infer_application(application, context)
      initial = @budget&.depth
      pending = [[:function, application]]
      child = application[1]
      actual = nil
      loop do
        unless actual
          if child in ["app", _, _] | ["proj", _, _, _]
            # infer を通らない子でも、キャッシュを引く前に深さと計算量を確認する。
            @budget&.enter
            actual = @comparisons&.cached_type(child, context)
            unless actual
              if child.first == "app"
                pending << [:function, child]
                child = child[1]
              else
                pending << [:projection, child]
                child = child[3]
              end
              next
            end
          else
            actual = infer(child, context)
          end
        end

        action, term, function_type = pending.pop
        @budget&.restore(initial + pending.size)
        case action
        when :function
          type = actual.first == "pi" ? actual : whnf(actual, context)
          unless type.first == "pi"
            reject(:funExpected, "expected a function", term: term[1], application: term)
          end
          pending << [:argument, term, type]
          child = term[2]
          actual = nil
          next
        when :argument
          actual = application_result(term, function_type, actual, context)
        when :projection
          _, name, index, value = term
          actual = with_comparisons do
            projected_field_type(name, index, value, whnf(actual, context), context)
          end
        end
        return actual if pending.empty?

        @comparisons&.remember_type(term, context, actual)
      end
    ensure
      @budget&.restore(initial)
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
