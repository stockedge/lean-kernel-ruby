# frozen_string_literal: true

module MiniLean
  module Environment
    def unsafe_mutual(definitions) = mutual(definitions, safety: :unsafe)

    # 先に全員の型を検査し、それから仮登録して相互参照を許す。
    # 非停止の可能性がある本体は、通常の簡約では展開しない。
    def mutual(definitions, safety:, levels: [])
      closed_declaration!
      previous = @safety
      saved = @schemes.dup
      raise Error, "invalid mutual group" if definitions.empty? || !%i[unsafe partial].include?(safety)
      @safety = safety
      with_levels(levels) do
        definitions.each_value { |type, _| universe(type) }
        definitions.each { |name, (type, _)| polymorphic(name, levels, type) }
        definitions.each_value { |type, body| check(body, type) }
      end
      definitions.each_key { |name| @restrictions[name] = safety }
    rescue Error
      @schemes = saved if saved
      raise
    ensure
      @safety = previous if previous
    end

    def polymorphic(name, params, type, body = nil, opaque: false, hint: 0)
      closed_declaration!
      valid = params.all?(Symbol) && (params & %i[max imax succ]).empty? && params.uniq == params
      raise Error, "invalid parameters" unless valid
      raise Error, "duplicate #{name}" if @schemes.key?(name) || @types.keys.any? { |k| k[1] == name }
      with_levels(params) do
        universe(type)
        check(body, type) if body
      end
      register_hint(name, hint) if body && !opaque
      @schemes[name] = [params, type, opaque ? nil : body]
      const(name, *params)
    end

    def theorem(name, type, proof)
      raise Error, "expected proposition" unless Levels.equal?(universe(type), 0)
      declare(name, type, proof, opaque: true)
    end

    def with_levels(params)
      previous = @params
      @params = params
      yield
    ensure
      @params = previous
    end

    private

    def validate_level(level)
      raise Error, "undeclared universe" unless (Levels.params(level) - @params).empty?
    end

    def lookup(key, body: false)
      _, name, levels = key
      levels = [1] if name == "Nat.rec" && levels.empty? # デモの既定値
      restriction = @restrictions[name]
      if restriction && @safety != :unsafe && @safety != restriction
        raise Error, "#{@safety} cannot use #{restriction} declaration #{name}"
      end
      levels.each { |level| validate_level(level) }
      if @schemes.key?(name)
        params, type, value = @schemes.fetch(name)
        raise Error, "universe arity: #{name}" unless params.size == levels.size
        return Levels.replace(body ? value : type, params.zip(levels).to_h)
      end
      return @values[key] if body
      @types.fetch(key) { raise Error, "unknown: #{name}" }
    end
  end
end
