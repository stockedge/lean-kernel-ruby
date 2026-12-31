# frozen_string_literal: true

module MiniLean
  # Lean.Kernel.Environment.addDeclWithoutChecking に対応する信頼済み入力専用の入口。
  # 型の合わない証明も入る。通常の登録や公式モジュールの再検査からは呼ばない。
  module TrustedImport
    # Lean Environment.add の constants.insert と同じく検査せず、同名情報を置き換える。
    def add_constant_info(info)
      unless info.is_a?(Environment::ConstantInfo)
        raise TypeError, "expected MiniLean::Environment::ConstantInfo"
      end

      unless %i[axiom definition theorem opaque quotient inductive constructor recursor].include?(info.kind)
        raise Error, "unsupported constant info kind: #{info.kind}"
      end

      extend_environment do |branch|
        branch.send(:install_constant_info, info)
      rescue Error => error
        error.capture_environment(branch)
        error.detach_details { |fields| copy_expression(fields, {}.compare_by_identity) }
        raise
      end
    end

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

    def install_constant_info(info)
      name = info.name
      affected_families = @family_details.filter_map do |family, details|
        family if details[:constructors]&.include?(name)
      end
      schemes = @schemes
      types = @types
      values = @values
      schemes.delete(name)
      types.delete_if { |key, _| key[1] == name }
      values.delete_if { |key, _| key[1] == name }
      [@priorities, @hidden_values, @exported_proofs, @family_details, @recursors, @records, @projections,
       @containers, @restrictions, @declaration_groups].each { |table| table.delete(name) }

      memo = {}.compare_by_identity
      stored = Environment::ConstantInfo.new(
        name: name.dup, kind: info.kind, levels: (info.levels || []).dup.freeze,
        type: copy_expression(info.type, memo), value: copy_expression(info.value, memo),
        safety: info.safety || :safe, details: copy_expression(info.details || {}, memo)
      )
      @constant_infos[name] = stored
      schemes[name] = [stored.levels, stored.type, stored.value]
      @declaration_kinds[name] = stored.kind
      @restrictions[name] = stored.safety unless stored.safety == :safe

      details = stored.details
      @declaration_groups[name] = details[:all] if details[:all]
      case stored.kind
      when :definition
        register_hint(name, details.fetch(:hint, 0))
      when :theorem
        register_hint(name, :opaque)
      when :opaque
        @hidden_values[name] = stored.value
      when :quotient, :inductive, :constructor
        @family_details[name] = details
        if stored.kind == :inductive
          rebuild_constant_info_family(name)
          params = details.fetch(:params, 0)
          if params.positive? && details[:constructors]
            @containers[name] = Inductive::Container.new(params, details[:constructors], details[:all] || [name])
          end
        elsif stored.kind == :constructor
          rebuild_constant_info_family(details[:inductive]) if details[:inductive]
        end
      when :recursor
        @family_details[name] = details
        install_constant_info_recursor(name, stored)
      end
      affected_families.each { |family| rebuild_constant_info_family(family) }
      rebuild_constant_info_recursors
    end

    # Compact projection/η tables are derived from the checked family and its
    # constructor metadata. Rebuild them after either half is re-imported so
    # insertion order cannot create a partial or stale record entry.
    def rebuild_constant_info_family(name)
      details = @family_details[name]
      return unless details && @declaration_kinds[name] == :inductive

      params = details.fetch(:params, 0)
      indices = details.fetch(:indices, 0)
      constructors = Array(details[:constructors])
      if constructors.one?
        ctor = constructors.first
        ctor_details = @family_details[ctor]
        unless @declaration_kinds[ctor] == :constructor && ctor_details&.fetch(:inductive, nil) == name
          @projections.delete(name)
          @records.delete(name)
          return
        end

        @projections[name] = [params, ctor, indices]
        unless indices.zero? && !details.fetch(:recursive, false)
          @records.delete(name)
          return
        end

        field_count = ctor_details.fetch(:fields, 0)
        @records[name] = [params, ctor, field_count]
      else
        @projections.delete(name)
        @records.delete(name)
      end
    end

    def rebuild_constant_info_recursors
      @family_details.each do |name, details|
        next unless @declaration_kinds[name] == :recursor

        info = @constant_infos[name]
        install_constant_info_recursor(name, info) if info
      end
    end

    def install_constant_info_recursor(name, info)
      details = info.details
      params = details.fetch(:params, 0)
      indices = details.fetch(:indices, 0)
      motives = details.fetch(:motives, 0)
      minors = details.fetch(:minors, 0)
      major_index = params + motives + minors + indices
      node = info.type
      major_domain = nil
      major_index.times do
        return unless node.is_a?(Array) && node.first == "pi"

        node = node[2]
      end
      major_domain = node[1] if node.is_a?(Array) && node.first == "pi"
      family_head, = spine(major_domain) if major_domain
      family = details[:family] || (family_head[1] if family_head&.first == "const")
      return unless family

      rules = Array(details[:rules]).each_with_object({}) do |rule, table|
        next unless rule.is_a?(Hash)

        ctor = rule[:constructor] || rule[:ctor]
        table[ctor] = rule if ctor
      end
      family_type = @schemes[family]&.at(1)
      family_type = family_type[2] while family_type.is_a?(Array) && family_type.first == "pi"
      large = details.fetch(:large, !(family_type.is_a?(Array) && family_type.first == "sort" && Levels.zero?(family_type[1])))
      @recursors[name] = Inductive::Recursor.new(params, params + motives + minors,
                                                 major_index + 1, family, large,
                                                 details.fetch(:k, false), rules)
    end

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
      @constant_infos.delete(name)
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
