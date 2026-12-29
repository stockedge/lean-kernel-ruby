# frozen_string_literal: true

require_relative "extensions"

module MiniLean
  # 実行中はオブジェクト、ファイル上では登録名で拡張を識別する。
  # 取り込んだ記録と手元で追加した記録を混ぜず、再出力時の重複を防ぐ。
  class PersistentEnvExtension < EnvExtension
    LEVELS = %i[exported server private].freeze
    attr_reader :name

    def initialize(name)
      raise ArgumentError, "expected an extension name" unless name.is_a?(String) && !name.empty?
      @name = name.dup.freeze
      super({ imported: {}, local: [] })
    end

    def add_entry(env, value, visibility: :exported)
      raise ArgumentError, "invalid extension visibility" unless LEVELS.include?(visibility)
      validate_json(value)
      modify_state(env) do |state|
        state.merge(local: state.fetch(:local) + [[visibility, value]])
      end
    end

    def get_module_entries(env, source)
      get_state(env).fetch(:imported).fetch(source, []).map(&:last)
    end

    def entries(env)
      records(env, include_imports: true).map(&:last)
    end

    def records(env, include_imports:)
      state = get_state(env)
      return state.fetch(:local) unless include_imports

      state.fetch(:imported).values.flatten(1) + state.fetch(:local)
    end

    def restore(env, modules)
      imported = modules.transform_values do |rows|
        rows.filter_map do |key, level, value|
          next unless key == name
          visibility = LEVELS.find { |item| item.to_s == level }
          raise Error, "invalid stored extension visibility" unless visibility
          validate_json(value)
          [visibility, value]
        end
      end
      set_state(env, { imported: imported, local: [] })
    end

    private

    def validate_json(value)
      case value
      when nil, true, false, Integer, String then return
      when Float then return if value.finite?
      when Array then return value.each { |v| validate_json(v) }
      when Hash
        return value.each_value { |v| validate_json(v) } if value.keys.all?(String)
      end
      raise ArgumentError, "expected a JSON value with string keys"
    end
  end
end
