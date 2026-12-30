# frozen_string_literal: true

module MiniLean
  # Lean.Kernel.Environment.addDeclWithoutChecking に対応する信頼済み入力専用の入口。
  # 型の合わない証明も入る。通常の登録や公式モジュールの再検査からは呼ばない。
  module TrustedImport
    def add_decl_without_checking(kind, **data)
      data = declaration_snapshot(data)
      extend_environment do |branch|
        branch.send(:import_declaration, kind, data)
      rescue Error => error
        error.capture_environment(branch)
        error.detach_details { |fields| copy_expression(fields, {}.compare_by_identity) }
        raise
      end
    end

    private

    def import_declaration(kind, data)
      case kind
      when :inductive, :quotient
        # 帰納型と商型には、公式にも検査を省略する経路がない。
        check_declaration(kind, data)
      when :mutual
        members = data.fetch(:members)
        validate_mutual_group(members, members.first&.fetch(:safety, :safe))

        members.each { |member| import_constant(:definition, **member) }
      when :axiom, :definition, :opaque, :theorem
        import_constant(kind, **data)
      else
        raise Error, "unknown declaration kind: #{kind}"
      end
    end

    def import_constant(kind, name:, type:, value: nil, levels: [], safety: :safe, hint: 0, all: nil)
      raise Error, "missing declaration body" if kind != :axiom && value.nil?
      # 同名の定義は後のものが残る。古い本体や展開ヒントを引き継がない。
      @types.delete_if { |key, _| key[1] == name }
      @values.delete_if { |key, _| key[1] == name }
      [@priorities, @restrictions, @hidden_values, @family_details,
       @recursors, @records, @projections, @containers].each { |table| table.delete(name) }
      # 新しい宣言に合わせて可視性と署名を更新する。Lean の getModuleIdxFor? は
      # 定数の置換後も import 済みの map₁ を参照するため、@origins は維持する。
      [@import_visibility, @public_types, @internal_types, @exported_proofs].each do |table|
        table.delete(name)
      end
      @declaration_kinds[name] = kind
      @declaration_groups.delete(name)
      remember_group(name, all)
      @restrictions[name] = safety unless safety == :safe
      body = value if %i[definition theorem].include?(kind)
      @schemes[name] = [levels.dup.freeze, type, body]
      register_hint(name, hint) if kind == :definition
      register_hint(name, :opaque) if kind == :theorem
      remember_hidden(name, kind, value) if kind == :opaque
    end
  end
end
