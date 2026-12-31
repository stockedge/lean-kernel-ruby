# frozen_string_literal: true

require_relative "checker"

module MiniLean
  # A deliberately small named-syntax elaborator. Surface expressions are arrays:
  # [:name, "x"], [:app, fn, arg], [:lam, "x", domain, body], and
  # [:pi, "x", domain, body]. Kernel terms remain the tagged arrays in Terms.
  class Elaborator
    include Terms

    class ElaborationError < Error; end

    attr_reader :checker

    def initialize(checker)
      @checker = checker
      @next_meta = 0
      @assignments = {}
    end

    # expected can be supplied to guide inference. The result is always checked
    # by the kernel after all metavariables have been instantiated.
    def elaborate(surface, expected: nil)
      @next_meta = 0
      @assignments = {}
      term, type = elaborate_node(surface, [], [])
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

    def fresh
      id = @next_meta
      @next_meta += 1
      ["mvar", id]
    end

    def elaborate_node(node, names, types)
      raise ElaborationError, "surface expression must be an array" unless node.is_a?(Array)
      case node
      in [:sort, Integer => level] if level >= 0
        term = sort(level)
        [term, checker.infer(term)]
      in [:nat, Integer => value] if value >= 0
        term = nat(value)
        [term, checker.infer(term)]
      in [:name, String => name]
        index = names.rindex(name)
        if index
          type = shift(types[index], names.length - index)
          return [var(names.length - index - 1), type]
        end
        constant = checker.const(name)
        [constant, checker.infer(constant)]
      in [:app, fn, *args]
        term, type = elaborate_node(fn, names, types)
        args.each do |arg|
          context = types.reverse
          type = checker.whnf(instantiate(type), context)
          unless type.first == "pi"
            raise ElaborationError, "cannot apply a term whose type is not a function"
          end
          while binder_info(type) != "default"
            implicit = fresh
            term = app(term, implicit)
            type = substitute(type[2], implicit)
            type = checker.whnf(instantiate(type), context)
            raise ElaborationError, "implicit arguments did not expose an explicit parameter" unless type.first == "pi"
          end
          argument, argument_type = elaborate_node(arg, names, types)
          unify(argument_type, type[1], names, types)
          term = app(term, argument)
          type = substitute(type[2], argument)
        end
        [term, instantiate(type)]
      in [:lam, String => name, domain_surface, body_surface]
        domain, domain_type = elaborate_node(domain_surface, names, types)
        checker.universe(domain, types.reverse)
        body, body_type = elaborate_node(body_surface, [*names, name], [*types, domain])
        [lam(domain, body, name: name), pi(domain, body_type, name: name)]
      in [:pi, String => name, domain_surface, body_surface]
        domain, = elaborate_node(domain_surface, names, types)
        checker.universe(domain, types.reverse)
        codomain, = elaborate_node(body_surface, [*names, name], [*types, domain])
        checker.universe(codomain, [domain, *types.reverse])
        term = pi(domain, codomain, name: name)
        [term, checker.infer(term, types.reverse)]
      else
        raise ElaborationError, "unknown surface expression: #{node.first.inspect}"
      end
    end

    def binder_info(type)
      type.size == 5 ? type[4] : "default"
    end

    def unify(left, right, names, types)
      left = instantiate(left)
      right = instantiate(right)
      return if left.equal?(right) || Terms.expr_eqv?(left, right)
      if left.is_a?(Array) && left.first == "mvar"
        assign(left[1], right, names, types)
      elsif right.is_a?(Array) && right.first == "mvar"
        assign(right[1], left, names, types)
      elsif left.is_a?(Array) && right.is_a?(Array) && left.first == right.first
        raise ElaborationError, "cannot unify expressions" unless left.length == right.length
        left.each_index.drop(1).each { |i| unify(left[i], right[i], names, types) }
      else
        raise ElaborationError, "type mismatch during elaboration"
      end
    end

    def assign(id, value, names, types)
      value = instantiate(value)
      raise ElaborationError, "occurs check failed for ?m#{id}" if contains_meta?(value, id)
      # De Bruijn references must fit the local context at the point of assignment.
      check_scope!(value, 0, types.length)
      @assignments[id] = value
    end

    def instantiate(term)
      return term unless term.is_a?(Array)
      return instantiate(@assignments.fetch(term[1])) if term.first == "mvar" && @assignments.key?(term[1])
      term.map { |child| instantiate(child) }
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
