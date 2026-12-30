# frozen_string_literal: true

module MiniLean
  # Lean.Kernel.Environment.addDeclCore と同様、成功したときだけ新しい環境を返す。
  module Declaration
    def add_decl_core(kind, max_heartbeats: 0, max_rec_depth: 0, max_memory: 0, cancelled: nil,
                      memory_usage: nil, memory_counter: nil, **data)
      # Lean 側の引数は USize。教材用 with_limits は Ruby の整数のまま扱う。
      max_heartbeats = kernel_usize(max_heartbeats)
      max_rec_depth = kernel_usize(max_rec_depth)
      max_memory = kernel_usize(max_memory)
      data = declaration_snapshot(data)
      extend_environment do |branch|
        branch.with_limits(max_heartbeats: max_heartbeats, max_rec_depth: max_rec_depth, max_memory: max_memory,
                           cancelled: cancelled, counter: Budget.kernel_counter,
                           memory_usage: memory_usage, memory_counter: memory_counter) do
          branch.send(:check_declaration, kind, data)
        end
      rescue Error => error
        error.capture_environment(branch)
        error.capture_declaration(kind, data)
        error.detach_details { |fields| copy_expression(fields, {}.compare_by_identity) }
        raise
      end
    end

    private

    def kernel_usize(value)
      raise Error, "limits must be natural numbers" unless value.is_a?(Integer) && value >= 0
      value & Budget::USIZE_MAX
    end

    def check_declaration(kind, data)
      with_kernel_arithmetic { dispatch_declaration(kind, data) }
    end

    def dispatch_declaration(kind, data)
      case kind
      when :inductive
        inductive(data.fetch(:families), **data.except(:families))
      when :quotient
        install_quotient(include_sound: false)
      when :mutual
        check_mutual_members(data.fetch(:members))
      when :definition
        definition(data.fetch(:name), data.fetch(:type), data.fetch(:value),
                   **data.except(:name, :type, :value))
      when :theorem
        theorem(data.fetch(:name), data.fetch(:type), data.fetch(:value),
                **data.except(:name, :type, :value))
      when :opaque, :axiom
        check_constant(kind, **data)
      else
        raise Error, "unknown declaration kind: #{kind}"
      end
    end

    def check_constant(kind, name:, type:, levels: [], safety: :safe, value: nil, all: nil)
      raise Error, "invalid safety" unless %i[safe unsafe].include?(safety)
      if kind == :axiom
        raise Error, "axiom has a body" unless value.nil?
        return unsafe_axiom(name, levels, type) if safety == :unsafe
        return polymorphic(name, levels, type)
      end

      raise Error, "missing opaque body" if value.nil?
      return unsafe_opaque(name, levels, type, value, all: all) if safety == :unsafe
      polymorphic(name, levels, type, value, opaque: true, all: all)
    end

    # リストを Hash にすると重複名が消えるため、名前と宣言のペアのまま渡す。
    def check_mutual_members(members)
      safety = members.first&.fetch(:safety, :safe)
      levels = members.first&.fetch(:levels, []) || []
      mutual(members, safety: safety, levels: levels)
    end
  end
end
