# frozen_string_literal: true

require_relative "checker"

module MiniLean
  # A deliberately small named-syntax elaborator. Surface expressions are arrays:
  # [:name, "x"], [:app, fn, arg], [:lam, "x", domain, body],
  # [:pi, "x", domain, body], and [:let, "x", type_or_nil, value, body].
  # Kernel terms remain the tagged arrays in Terms.
  class Elaborator
    include Terms

    class ElaborationError < Error; end

    attr_reader :checker

    def initialize(checker)
      @checker = checker
      @next_meta = 0
      @assignments = {}
      @meta_scopes = {}
    end

    # expected can be supplied to guide inference. The result is always checked
    # by the kernel after all metavariables have been instantiated.
    def elaborate(surface, expected: nil)
      @next_meta = 0
      @assignments = {}
      @meta_scopes = {}
      term, type = elaborate_node(surface, [], [], [])
      unify(type, expected, [], []) if expected
      term = instantiate(term)
      type = instantiate(type)
      raise ElaborationError, "unsolved metavariable in elaborated term" if contains_meta?(term) || contains_meta?(type)
      expected ? checker.check(term, instantiate(expected)) : checker.check(term, type)
      [term, type]
    rescue Error => error
      raise error if error.is_a?(ElaborationError)
      raise ElaborationError, error.message
    end

    private

    def fresh(context_size: 0)
      id = @next_meta
      @next_meta += 1
      @meta_scopes[id] = context_size
      ["mvar", id]
    end

    def elaborate_node(node, names, types, entries)
      raise ElaborationError, "surface expression must be an array" unless node.is_a?(Array)
      case node
      in [:sort, Integer => level] if level >= 0
        term = sort(level)
        [term, checker.infer(term)]
      in [:nat, Integer => value] if value >= 0
        term = nat(value)
        [term, checker.infer(term)]
      in [:hole]
        term_hole = fresh(context_size: types.length)
        type_hole = fresh(context_size: types.length)
        [term_hole, type_hole]
      in [:name, String => name]
        index = names.rindex(name)
        if index
          type = shift(types[index], names.length - index)
          return [var(names.length - index - 1), type]
        end
        constant = checker.const(name)
        [constant, checker.infer(constant)]
      in [:app, fn, *args]
        term, type = elaborate_node(fn, names, types, entries)
        args.each do |arg|
          context = entries.reverse
          type = checker.whnf(instantiate(type, context_size: types.length), context)
          unless type.first == "pi"
            raise ElaborationError, "cannot apply a term whose type is not a function"
          end
          while binder_info(type) != "default"
            implicit = fresh(context_size: types.length)
            term = app(term, implicit)
            type = substitute(type[2], implicit)
            type = checker.whnf(instantiate(type, context_size: types.length), context)
            raise ElaborationError, "implicit arguments did not expose an explicit parameter" unless type.first == "pi"
          end
          argument, argument_type = elaborate_node(arg, names, types, entries)
          unify(argument_type, type[1], names, types)
          term = app(term, argument)
          type = substitute(type[2], argument)
        end
        [term, instantiate(type, context_size: types.length)]
      in [:lam, String => name, domain_surface, body_surface]
        domain, = elaborate_node(domain_surface, names, types, entries)
        checker.universe(domain, entries.reverse)
        entry = Context::LocalAssumption.new(domain, name, "default").freeze
        body, body_type = elaborate_node(body_surface, [*names, name], [*types, domain], [*entries, entry])
        [lam(domain, body, name: name), pi(domain, body_type, name: name)]
      in [:pi, String => name, domain_surface, body_surface]
        domain, = elaborate_node(domain_surface, names, types, entries)
        checker.universe(domain, entries.reverse)
        entry = Context::LocalAssumption.new(domain, name, "default").freeze
        codomain, = elaborate_node(body_surface, [*names, name], [*types, domain], [*entries, entry])
        checker.universe(codomain, [entry, *entries.reverse])
        term = pi(domain, codomain, name: name)
        [term, checker.infer(term, entries.reverse)]
      in [:let, String => name, type_surface, value_surface, body_surface]
        value, value_type = elaborate_node(value_surface, names, types, entries)
        let_type = if type_surface.nil?
          value_type
        else
          declared_type, = elaborate_node(type_surface, names, types, entries)
          checker.universe(declared_type, entries.reverse)
          checker.check(value, declared_type, entries.reverse, mismatch_kind: :letTypeMismatch, let_name: name)
          declared_type
        end
        definition = Context::LocalDefinition.new(let_type, value, name).freeze
        body, body_type = elaborate_node(body_surface, [*names, name], [*types, let_type], [*entries, definition])
        term = bind(let_type, value, body, name: name)
        [term, substitute(body_type, value)]
      else
        raise ElaborationError, "unknown surface expression: #{node.first.inspect}"
      end
    end

    def binder_info(type)
      type.size == 5 ? type[4] : "default"
    end

    def unify(left, right, names, types)
      left = instantiate(left, context_size: types.length)
      right = instantiate(right, context_size: types.length)
      return if left.equal?(right) || left == right
      return if expression_node?(left) && expression_node?(right) && Terms.expr_eqv?(left, right)
      if left.is_a?(Array) && left.first == "mvar"
        assign(left[1], right, names, types)
      elsif right.is_a?(Array) && right.first == "mvar"
        assign(right[1], left, names, types)
      elsif left.is_a?(Array) && right.is_a?(Array) && expression_tag?(left.first) && left.first == right.first
        unify_expression(left, right, names, types)
      elsif left.is_a?(Array) && right.is_a?(Array)
        # Level argument lists and other data arrays have no expression tag:
        # compare every element instead of treating element zero as a tag.
        raise ElaborationError, "cannot unify expressions" unless left.length == right.length
        left.each_index { |i| unify(left[i], right[i], names, types) }
      else
        raise ElaborationError, "type mismatch during elaboration"
      end
    end

    def expression_tag?(tag)
      %w[sort var const nat str fvar local mdata proj app lam pi let mvar].include?(tag)
    end

    def expression_node?(term)
      term.is_a?(Array) && expression_tag?(term.first)
    end

    def unify_expression(left, right, names, types)
      case left.first
      when "lam", "pi"
        unify(left[1], right[1], names, types)
        unify(left[2], right[2], [*names, "_"], [*types, left[1]])
      when "let"
        unify(left[1], right[1], names, types)
        unify(left[2], right[2], names, types)
        unify(left[3], right[3], [*names, "_"], [*types, left[1]])
      when "mdata"
        raise ElaborationError, "cannot unify expressions" unless left.length == 3 && right.length == 3 && left[1] == right[1]
        unify(left[2], right[2], names, types)
      when "proj"
        raise ElaborationError, "cannot unify expressions" unless left.length == 4 && right.length == 4 && left[1, 2] == right[1, 2]
        unify(left[3], right[3], names, types)
      else
        raise ElaborationError, "cannot unify expressions" unless left.length == right.length
        left.each_index.drop(1).each { |i| unify(left[i], right[i], names, types) }
      end
    end

    def assign(id, value, names, types)
      value = instantiate(value, context_size: types.length)
      raise ElaborationError, "occurs check failed for ?m#{id}" if contains_meta?(value, id)
      # De Bruijn references must fit the local context at the point of assignment.
      check_scope!(value, 0, types.length)
      meta_scope = @meta_scopes.fetch(id, 0)
      extra_binders = types.length - meta_scope
      raise ElaborationError, "metavariable assignment escapes its local context" if extra_binders.negative?
      @assignments[id] = lower_context(value, extra_binders)
    end

    def instantiate(term, context_size: 0, depth: 0)
      return term unless term.is_a?(Array)
      if term.first == "mvar" && @assignments.key?(term[1])
        scope = @meta_scopes.fetch(term[1], 0)
        current_scope = context_size + depth
        raise ElaborationError, "metavariable escaped its local context" if current_scope < scope
        assigned = instantiate(@assignments.fetch(term[1]), context_size: scope)
        return shift(assigned, current_scope - scope)
      end

      children = Terms::VARIABLE_CHILDREN[term.first]
      if children
        result = term.dup
        children.each do |index, added_depth|
          result[index] = instantiate(term[index], context_size: context_size, depth: depth + added_depth)
        end
        result
      else
        term.map { |child| instantiate(child, context_size: context_size, depth: depth) }
      end
    end

    def lower_context(term, count)
      return term if count.zero?
      map_vars(term) do |index, depth|
        if index < depth
          var(index)
        elsif index < depth + count
          raise ElaborationError, "metavariable assignment escapes its local context"
        else
          var(index - count)
        end
      end
    end

    def contains_meta?(term, id = nil)
      return false unless term.is_a?(Array)
      return id.nil? || term[1] == id if term.first == "mvar"
      term.any? { |part| contains_meta?(part, id) }
    end

    def check_scope!(term, depth, context_size)
      return unless term.is_a?(Array)
      if term.first == "var"
        index = term[1]
        raise ElaborationError, "metavariable assignment escapes its local context" unless index.is_a?(Integer) && index >= 0 && index < depth + context_size
      end
      Terms::VARIABLE_CHILDREN.fetch(term.first, []).each do |child_index, added_depth|
        check_scope!(term[child_index], depth + added_depth, context_size)
      end
    end
  end
end
