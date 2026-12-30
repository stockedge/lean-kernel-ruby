# frozen_string_literal: true

require_relative "extensions"

module MiniLean
  # 実行中はオブジェクト、ファイル上では登録名で拡張を識別する。
  # 取り込んだ記録と手元で追加した記録を混ぜず、再出力時の重複を防ぐ。
  class PersistentEnvExtension < EnvExtension
    LEVELS = %i[exported server private].freeze
    attr_reader :name

    def initialize(name, mode: :main_only, track_gen: false)
      raise ArgumentError, "expected an extension name" unless name.is_a?(String) && !name.empty?
      @name = name.dup.freeze
      super({ imported: {}, state: initial_state }, mode: mode, track_gen: track_gen)
    end

    # Lean の getState / modifyState は、モジュール別の記録を外に出さない。
    def get_state(env, mode: @mode, async_decl: nil)
      env.extension_entry(self, mode: mode, async_decl: async_decl).state.fetch(:state)
    end

    def modify_state(env, **options)
      super(env, **options) { |data| data.merge(state: yield(data.fetch(:state))) }
    end

    def add_entry(env, value, visibility: :exported, **options)
      raise ArgumentError, "invalid extension visibility" unless LEVELS.include?(visibility)
      validate_json(value)
      modify_state(env, **options) { |state| state + [[visibility, value]] }
    end

    def get_module_entries(env, source, level: :exported)
      rows = case level
             when :exported then module_entries_by_level(env).fetch(:exported, imported_records(env))
             when :server, :private then module_entries_by_level(env).fetch(:server, imported_records(env))
             when :selected then imported_records(env)
             else raise ArgumentError, "invalid module entry level"
             end
      rows.fetch(source, []).map(&:last)
    end

    # Lean ではインタプリタ用 IR の記録を通常の拡張状態と分けて保持する。
    # Ruby 側で復元できるのは、ここに明示的に渡された記録だけ。
    def get_module_ir_entries(env, source)
      ir_imported_records(env).fetch(source, []).map(&:last)
    end

    def entries(env)
      records(env, include_imports: true).map(&:last)
    end

    def records(env, include_imports:)
      local = get_state(env)
      return local unless include_imports

      imported_records(env).values.flatten(1) + local
    end

    def export_entries(env, include_imports:)
      rows = records(env, include_imports: include_imports)
      LEVELS.each_with_index.to_h do |scope, i|
        [scope, rows.select { |level, _| LEVELS.index(level) <= i }]
      end
    end

    def restore(env, modules, ir_modules: {}, module_entries_by_level: {}, options: {})
      options = snapshot(options)
      imported = restore_module_records(modules)
      ir_imported = restore_module_records(ir_modules)
      unless module_entries_by_level.is_a?(Hash) &&
          module_entries_by_level.keys.all? { |level| %i[exported server].include?(level) }
        raise ArgumentError, "expected exported and server module entry tables"
      end
      level_records = module_entries_by_level.to_h do |level, rows|
        [level, restore_module_records(rows)]
      end
      data = snapshot({ imported: imported, ir_imported: ir_imported,
                        module_entries_by_level: level_records })
      imported = data.fetch(:imported).values.map { |rows| rows.map(&:last).freeze }.freeze
      state = invoke_add_imported(imported, env, options)
      entry = Entry.new(snapshot(data.merge(state: state)), initial_entry.generation)
      env.extend_environment { |branch| branch.send(:write_extension, self, entry, entry) }
    end

    private

    def initial_state = []
    def add_imported(_modules, env: nil) = initial_state
    def imported_records(env) = env.extension_entry(self, mode: @mode).state.fetch(:imported)
    def ir_imported_records(env) = env.extension_entry(self, mode: @mode).state.fetch(:ir_imported, {})
    def module_entries_by_level(env) = env.extension_entry(self, mode: @mode).state.fetch(:module_entries_by_level, {})

    def restore_module_records(modules)
      raise ArgumentError, "expected module records" unless modules.is_a?(Hash)
      modules.transform_values do |rows|
        raise ArgumentError, "expected extension rows" unless rows.is_a?(Array)
        rows.filter_map do |key, level, value|
          next unless key == name
          visibility = LEVELS.find { |item| item.to_s == level }
          raise Error, "invalid stored extension visibility" unless visibility
          validate_json(value)
          [visibility, value]
        end
      end
    end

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

    def invoke_add_imported(modules, env, options)
      parameters = method(:add_imported).parameters
      keywords = parameters.select { |kind, _| %i[key keyreq].include?(kind) }.map(&:last)
      if parameters.any? { |kind, _| kind == :keyrest }
        return add_imported(modules, env: env, options: options)
      end
      kwargs = {}
      kwargs[:env] = env if keywords.include?(:env)
      kwargs[:options] = options if keywords.include?(:options)
      return add_imported(modules, **kwargs) unless kwargs.empty?

      positional = parameters.count { |kind, _| %i[req opt].include?(kind) }
      return add_imported(modules, env, options) if positional >= 3
      return add_imported(modules, env) if positional >= 2 || parameters.any? { |kind, _| kind == :rest }

      add_imported(modules)
    end
  end

  # Lean の PersistentEnvExtension α β σ に対応。
  # 保存する値 α、手元で加える値 β、計算に使う状態 σ はそれぞれ異なってよい。
  class CustomPersistentExtension < PersistentEnvExtension
    def initialize(name, initial: nil, initial_factory: nil, add_imported:, add_entry:, export_entries:, **options)
      raise ArgumentError, "choose initial state or initial_factory" if initial_factory && !initial.nil?
      @initial_state = snapshot(initial_factory ? initial_factory.call : initial)
      @importer = add_imported
      @reducer = add_entry
      @exporter = export_entries
      super(name, **options)
    end

    def add_entry(env, value, **options)
      modify_state(env, **options) { |state| @reducer.call(state, value) }
    end

    # 各範囲の出力は独立。公開用の要約を内部用の詳細に置き換えることもできる。
    def export_entries(env, include_imports:)
      outputs = @exporter.call(env, get_state(env))
      LEVELS.to_h do |scope|
        values = outputs.fetch(scope)
        raise ArgumentError, "expected an array of exported entries" unless values.is_a?(Array)
        rows = values.map do |value|
          validate_json(value)
          [scope, value]
        end
        if include_imports
          parents = imported_records(env).values.flatten(1)
          rows = parents.select { |level, _| level == scope } + rows
        end
        [scope, rows]
      end
    end

    def records(env, include_imports:)
      export_entries(env, include_imports: include_imports).fetch(:private)
    end

    private

    def initial_state = @initial_state
    def add_imported(modules, env: nil, options: {})
      # Lean's addImportedFn runs in ImportM and can inspect the importing
      # environment. Keep the original one-argument callback shape usable.
      parameters = if @importer.respond_to?(:parameters)
                     @importer.parameters
                   else
                     @importer.method(:call).parameters
                   end
      keywords = parameters.select { |kind, _| %i[key keyreq].include?(kind) }.map(&:last)
      if parameters.any? { |kind, _| kind == :keyrest }
        return @importer.call(modules, env: env, options: options)
      end
      kwargs = {}
      kwargs[:env] = env if keywords.include?(:env)
      kwargs[:options] = options if keywords.include?(:options)
      return @importer.call(modules, **kwargs) unless kwargs.empty?

      positional = parameters.count { |kind, _| %i[req opt].include?(kind) }
      return @importer.call(modules, env, options) if positional >= 3
      return @importer.call(modules, env) if positional >= 2 || parameters.any? { |kind, _| kind == :rest }

      @importer.call(modules)
    end
  end

  # OLean ファイルは extension 名とデータだけを渡す。Ruby callback は明示登録した
  # factory からだけ生成し、ファイルの内容を Ruby コードとして評価しない。
  module PersistentEnvExtensionRegistry
    @mutex = Mutex.new
    @factories = {}

    module_function

    def register(name, &factory)
      raise ArgumentError, "expected an extension name" unless name.is_a?(String) && !name.empty?
      raise ArgumentError, "expected an extension factory" unless factory

      @mutex.synchronize do
        raise ArgumentError, "persistent extension already registered: #{name}" if @factories.key?(name)

        @factories = @factories.merge(name.dup.freeze => factory).freeze
      end
      name
    end

    def unregister(name)
      @mutex.synchronize { @factories = @factories.reject { |key, _| key == name }.freeze }
      nil
    end

    def instantiate
      registrations = @mutex.synchronize { @factories.to_a }
      extensions = registrations.map do |name, factory|
        extension = factory.call
        unless extension.is_a?(PersistentEnvExtension) && extension.name == name
          raise Error, "persistent extension factory returned the wrong extension for #{name}"
        end
        extension
      end
      names = extensions.map(&:name)
      raise Error, "duplicate persistent extension name" unless names.uniq.size == names.size

      extensions
    end
  end
end
