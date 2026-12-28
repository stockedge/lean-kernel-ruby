# frozen_string_literal: true

module MiniLean
  module Environment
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
        entries.each { |_, (type, body)| check(body, type) }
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
      @types.fetch(key) { raise Error, "unknown: #{name}" }
    end
  end
end
