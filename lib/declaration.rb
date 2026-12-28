# frozen_string_literal: true

module MiniLean
  # Lean.Kernel.Environment.addDeclCore と同様、成功したときだけ新しい環境を返す。
  module Declaration
    def add_decl_core(kind, max_heartbeats: 0, max_rec_depth: 0, cancelled: nil, **data)
      extend_environment do |branch|
        branch.with_limits(max_heartbeats: max_heartbeats, max_rec_depth: max_rec_depth,
                           cancelled: cancelled) do
          branch.send(:check_declaration, kind, data)
        end
      rescue Error => error
        error.capture_environment(branch)
        error.capture_declaration(kind, data)
        raise
      end
    end

    private

    def check_declaration(kind, data)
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
      raise Error, "empty mutual definition" if members.empty?
      safety = members.first.fetch(:safety, :safe)
      levels = members.first.fetch(:levels, [])
      definitions = members.map do |member|
        raise Error, "mixed safety" unless member.fetch(:safety, :safe) == safety
        raise Error, "mixed universe parameters" unless member.fetch(:levels, []) == levels
        [member.fetch(:name), [member.fetch(:type), member.fetch(:value), member.fetch(:hint, 0), member[:all]]]
      end
      mutual(definitions, safety: safety, levels: levels)
    end
  end
end
