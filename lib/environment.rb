# frozen_string_literal: true

module MiniLean
  module Environment
    # unsafe な公理・不透明宣言も型と、存在する場合は本体を検査する。
    def unsafe_opaque(name, levels, type, body = nil)
      previous = [@safety, @remaining_delta]
      @safety = :unsafe
      @remaining_delta = 10_000
      polymorphic(name, levels, type, body, opaque: true)
      @restrictions[name] = :unsafe
    ensure
      @safety, @remaining_delta = previous
    end

    def unsafe_mutual(definitions) = mutual(definitions, safety: :unsafe)

    # 型は旧環境で検査し、本体は全員を仮登録した環境で検査する。
    # 名前の重複を検出できるように、Hash のほかにペアの配列も受け取る。
    def mutual(definitions, safety:, levels: [], delta_limit: 10_000)
      closed_declaration!
      entries = definitions.to_a
      names = entries.map(&:first)
      raise Error, "invalid mutual group" if entries.empty? || !%i[unsafe partial].include?(safety)
      raise Error, "duplicate mutual name" unless names.uniq == names
      raise Error, "invalid delta limit" unless delta_limit.is_a?(Integer) && delta_limit.positive?

      previous = [@safety, @remaining_delta]
      saved = [@schemes, @restrictions, @priorities].map(&:dup)
      @safety = safety
      @remaining_delta = delta_limit
      with_levels(levels) do
        entries.each { |_, (type, _)| universe(type) }
        entries.each do |name, (type, body, hint)|
          polymorphic(name, levels, type)
          @schemes.fetch(name)[2] = body
          @restrictions[name] = safety
          register_hint(name, hint || 0)
        end
        entries.each do |name, (type, body)|
          validate_closed(name, body)
          check(body, type, mismatch_kind: :declTypeMismatch)
        end
      end
      committed = true
    rescue SystemStackError
      raise Error, "recursive definition exceeded stack depth"
    ensure
      @schemes, @restrictions, @priorities = saved if saved && !committed
      @safety, @remaining_delta = previous if previous
    end

    def polymorphic(name, params, type, body = nil, opaque: false, hint: 0)
      closed_declaration!
      valid = params.all?(Symbol) && params.uniq == params
      raise Error, "invalid parameters" unless valid
      check_name(name)
      with_levels(params) do
        validate_closed(name, type)
        universe(type)
        unless body.nil?
          validate_closed(name, body)
          check(body, type, mismatch_kind: :declTypeMismatch)
        end
      end
      register_hint(name, hint) if body && !opaque
      @schemes[name] = [params, type, opaque ? nil : body]
      const(name, *params)
    end

    # 同じ定理が複数のモジュールに現れた場合も、全証明を登録前に検査する。
    def theorem(name, type, proof, levels: [], alternatives: [])
      closed_declaration!
      check_name(name)
      raise Error, "invalid parameters" unless levels.all?(Symbol) && levels.uniq == levels
      with_levels(levels) do
        validate_closed(name, type)
        unless Levels.equal?(universe(type), 0)
          reject(:thmTypeIsNotProp, "expected proposition", name: name, term: type)
        end
        [proof, *alternatives].each do |candidate|
          raise Error, "missing proof" if candidate.nil?
          validate_closed(name, candidate)
          check(candidate, type, mismatch_kind: :declTypeMismatch)
        end
      end
      @schemes[name] = [levels.dup.freeze, type, nil]
      const(name, *levels)
    end

    # 比較用に宣言時の宇宙変数名を返す。呼び出し元から環境を変更させない。
    def level_params(name)
      return @schemes.fetch(name).first.dup if @schemes.key?(name)
      return [] if @types.each_key.any? { |key| key[1] == name }

      reject(:unknownConstant, "unknown: #{name}", name: name)
    end

    def with_levels(params)
      previous = @params
      @params = params
      yield
    ensure
      @params = previous
    end

    private

    def check_name(name)
      return unless @schemes.key?(name) || @types.each_key.any? { |key| key[1] == name }

      reject(:alreadyDeclared, "duplicate: #{name}", name: name)
    end

    def validate_level(level)
      raise Error, "undeclared universe" unless (Levels.params(level) - @params).empty?
    end

    def lookup(key, body: false)
      _, name, levels = key
      restriction = @restrictions[name]
      if restriction && @safety != :unsafe && @safety != restriction
        raise Error, "#{@safety} cannot use #{restriction} declaration #{name}"
      end
      if restriction && body
        raise Error, "recursive unfolding limit reached" if @remaining_delta.zero?
        @remaining_delta -= 1
      end
      levels.each { |level| validate_level(level) }
      if @schemes.key?(name)
        params, type, value = @schemes.fetch(name)
        raise Error, "universe arity: #{name}" unless params.size == levels.size
        return Levels.replace(body ? value : type, params.zip(levels).to_h)
      end
      return @values[key] if body
      return @types.fetch(key) if @types.key?(key)
      raise Error, "universe arity: #{name}" if @types.keys.any? { |k| k[1] == name }
      reject(:unknownConstant, "unknown: #{name}", name: name)
    end
  end
end
