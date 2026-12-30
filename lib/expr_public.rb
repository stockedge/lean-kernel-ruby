# frozen_string_literal: true

module MiniLean
  # expr.cpp で公開されている、式を変えずに調べる操作。
  module ExprPublic
    ATOMIC_EXPR_TAGS = %w[var sort const nat str mvar fvar].freeze
    EXPR_KIND_TAGS = {
      bvar: %w[var], fvar: %w[fvar], const: %w[const], mvar: %w[mvar],
      app: %w[app], lambda: %w[lam], pi: %w[pi], let: %w[let], sort: %w[sort],
      lit: %w[nat str], mdata: %w[mdata], proj: %w[proj]
    }.freeze

    def is_kind?(term, kind) = ExprPublic.is_kind?(term, kind)
    def is_bvar?(term) = ExprPublic.is_kind?(term, :bvar)
    def is_fvar?(term) = ExprPublic.is_kind?(term, :fvar)
    def is_const?(term) = ExprPublic.is_kind?(term, :const)
    def is_mvar?(term) = ExprPublic.is_kind?(term, :mvar)
    def is_app?(term) = ExprPublic.is_kind?(term, :app)
    def is_lambda?(term) = ExprPublic.is_kind?(term, :lambda)
    def is_pi?(term) = ExprPublic.is_kind?(term, :pi)
    def is_let?(term) = ExprPublic.is_kind?(term, :let)
    def is_sort?(term) = ExprPublic.is_kind?(term, :sort)
    def is_lit?(term) = ExprPublic.is_kind?(term, :lit)
    def is_mdata?(term) = ExprPublic.is_kind?(term, :mdata)
    def is_proj?(term) = ExprPublic.is_kind?(term, :proj)
    def is_binding?(term) = is_lambda?(term) || is_pi?(term)
    def atomic?(term) = ExprPublic.atomic?(term)
    def have?(term) = ExprPublic.have?(term)
    def arrow?(term) = ExprPublic.arrow?(term)
    alias is_atomic atomic?
    alias is_have have?
    alias is_arrow arrow?
    def loose_bvar_range(term, depth = 0) = ExprPublic.loose_bvar_range(term, depth)
    def has_loose_bvar?(term, index) = ExprPublic.has_loose_bvar?(term, index)
    def consume_type_annotations(term) = ExprPublic.consume_type_annotations(term)

    def self.atomic?(term)
      term.is_a?(Array) && ATOMIC_EXPR_TAGS.include?(term.first)
    end

    def self.is_kind?(term, kind)
      tags = EXPR_KIND_TAGS[kind.to_sym]
      term.is_a?(Array) && tags&.include?(term.first) || false
    end

    def self.is_binding?(term)
      is_kind?(term, :lambda) || is_kind?(term, :pi)
    end

    def self.have?(term)
      term.is_a?(Array) && term.first == "let" && term[5] == true
    end

    def self.arrow?(term)
      term.is_a?(Array) && term.first == "pi" && !has_loose_bvar?(term[2], 0)
    end

    def self.loose_bvar_range(term, depth = 0)
      range = 0
      stack = [[term, depth]]
      seen = {}
      until stack.empty?
        node, current_depth = stack.pop
        next unless node.is_a?(Array)
        key = [node.object_id, current_depth]
        next if seen[key]
        seen[key] = true
        case node.first
        when "var"
          range = [range, node[1] + 1 - current_depth].max if node[1] >= current_depth
        when "mdata", "proj" then stack << [node.last, current_depth]
        when "app" then stack << [node[1], current_depth] << [node[2], current_depth]
        when "lam", "pi" then stack << [node[1], current_depth] << [node[2], current_depth + 1]
        when "let"
          stack << [node[1], current_depth] << [node[2], current_depth] << [node[3], current_depth + 1]
        end
      end
      range
    end

    def self.has_loose_bvar?(term, index)
      has_loose_bvar_at?(term, index, 0)
    end

    def self.consume_type_annotations(term)
      loop do
        if term in ["app", ["const", "outParam" | "semiOutParam", _], argument]
          term = argument
        elsif term in ["app", ["app", ["const", "optParam" | "autoParam", _], argument], _default]
          term = argument
        else
          return term
        end
      end
    end

    def self.has_loose_bvar_at?(term, index, depth)
      stack = [[term, depth]]
      seen = {}
      until stack.empty?
        node, current_depth = stack.pop
        next unless node.is_a?(Array)
        key = [node.object_id, current_depth]
        next if seen[key]
        seen[key] = true
        case node.first
        when "var" then return true if node[1] == index + current_depth
        when "mdata", "proj" then stack << [node.last, current_depth]
        when "app" then stack << [node[1], current_depth] << [node[2], current_depth]
        when "lam", "pi" then stack << [node[1], current_depth] << [node[2], current_depth + 1]
        when "let"
          stack << [node[1], current_depth] << [node[2], current_depth] << [node[3], current_depth + 1]
        end
      end
      false
    end
    private_class_method :has_loose_bvar_at?
  end
end
