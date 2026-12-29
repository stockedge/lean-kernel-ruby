# frozen_string_literal: true

require_relative "async_declaration"
require_relative "async_environment"

module MiniLean
  # 登録したオブジェクト自身が拡張の識別子。同じ初期値を持つ拡張も区別する。
  class EnvExtension
    attr_reader :mode
    ASYNC = %i[async_main async_worker].freeze
    MODES = (%i[main_only local sync] + ASYNC).freeze

    def initialize(initial, mode: :main_only, track_gen: false)
      raise ArgumentError, "unknown extension mode" unless MODES.include?(mode)
      if track_gen && !%i[main_only local].include?(mode)
        raise ArgumentError, "only local and main_only extensions can track generations"
      end

      @mode = mode
      @track_gen = track_gen
      @initial = snapshot(initial)
      freeze
    end

    Entry = Data.define(:state, :generation)

    def initial_entry = Entry.new(@initial, @track_gen ? 0 : nil)
    def get_state(env, mode: @mode, async_decl: nil)
      env.extension_entry(self, mode: mode, async_decl: async_decl).state
    end

    def get_gen(env)
      env.extension_entry(self).generation || raise(Error, "extension does not track generations")
    end

    def set_state(env, value, **options)
      modify_state(env, **options) { value }
    end

    def modify_state(env, bump_gen: true, mode: @mode, async_decl: nil)
      env.validate_extension_write(mode, async_decl)
      old = env.extension_entry(self)
      state = snapshot(yield old.state)
      generation = old.generation
      generation += 1 if generation && bump_gen
      entry = Entry.new(state, generation)
      # 同期更新は両方の表に同じ関数を適用する。直前の値が異なることがある。
      if mode == :sync || ASYNC.include?(mode)
        checked = env.extension_entry(self, mode: :sync)
        updated = checked.equal?(old) ? entry : checked.with(state: snapshot(yield checked.state))
      end
      env.extend_environment do |branch|
        branch.send(:write_extension, self, entry, updated)
      end
    end

    private

    # 呼び出し元が配列や文字列を書き換えても、過去の環境に影響させない。
    def snapshot(value)
      case value
      when nil, true, false, Integer, Float, Symbol then value
      when String then value.dup.freeze
      when Array then value.map { |item| snapshot(item) }.freeze
      when Hash then value.to_h { |k, v| [snapshot(k), snapshot(v)] }.freeze
      else raise ArgumentError, "unsupported extension state"
      end
    end
  end

  module Extensions
    def persistent_extensions
      @extensions.keys.grep(PersistentEnvExtension)
    end

    def async_environment(module_mode: false) = AsyncEnvironment.new(self, module_mode: module_mode)

    def extension_entry(extension, mode: :local, async_decl: nil)
      validate_extension_access(mode, async_decl)
      table = case mode
              when :sync then @checked_extensions
              when :async_worker then @worker_states.fetch(async_decl, @extensions)
              else @extensions
              end
      table.fetch(extension) { raise Error, "extension not registered in this environment" }
    end

    def validate_extension_write(mode, name)
      validate_extension_access(mode, name)
      return unless @async_prefix
      raise Error, "main_only extension on worker" if mode == :main_only
      if EnvExtension::ASYNC.include?(mode)
        valid = mode == :async_worker && name == @async_prefix
        valid ||= mode == :async_main && name.start_with?("#{@async_prefix}.")
        raise Error, "extension write outside async declaration" unless valid
      end
    end

    # 宣言の検査は独立した枝で行う。Thread#value は成功時に新しい環境を返し、
    # 検査失敗時には例外を呼び出し元に伝える。
    def add_decl_async(kind, name:, **data, &prepare)
      begin_async_declaration(kind, name: name).start(**data, &prepare)
    end

    def begin_async_declaration(kind, name:)
      raise Error, "expected a declaration name" unless name.is_a?(String) && !name.empty?
      if @async_prefix && !name.start_with?("#{@async_prefix}.")
        raise Error, "declaration outside async prefix"
      end
      name = name.dup.freeze
      parent = Branch.new(@extensions, @async_prefix, @worker_token)
      worker = dup
      worker.send(:enter_worker, name)
      AsyncDeclaration.new(name, kind, worker, parent)
    end

    # 各世代はゼロから始まり、追跡対象の書き込みごとに一つだけ増える。
    def tracked_gen
      @extensions.each_value.sum { |entry| entry.generation || 0 }
    end

    # 通常の宣言は引き継ぎ、拡張の状態だけを検査済みの側から取り出す。
    def to_kernel_env
      extend_environment { |branch| branch.send(:restore_checked_extensions) }
    end

    private

    Branch = Data.define(:extensions, :prefix, :token)
    attr_reader :worker_token

    def validate_extension_access(mode, name)
      raise Error, "unknown extension mode" unless EnvExtension::MODES.include?(mode)
      if EnvExtension::ASYNC.include?(mode) && (!name.is_a?(String) || name.empty?)
        raise Error, "missing async declaration"
      end
    end

    def enter_worker(name)
      @async_prefix = name
      @worker_token = Object.new
    end

    def finish_worker(parent, name)
      @worker_states = @worker_states.merge(name => @extensions).freeze
      @extensions = parent.extensions
      @async_prefix = parent.prefix
      @worker_token = parent.token
    end

    def register_extensions(extensions)
      @extensions = extensions.to_h { |extension| [extension, extension.initial_entry] }.freeze
      names = persistent_extensions.map(&:name)
      raise ArgumentError, "duplicate persistent extension name" unless names.uniq.size == names.size
      @checked_extensions = @extensions
      @worker_states = {}.freeze
    end

    def write_extension(extension, entry, checked)
      @extensions = @extensions.merge(extension => entry).freeze
      @checked_extensions = @checked_extensions.merge(extension => checked).freeze if checked
    end

    def restore_checked_extensions
      @extensions = @checked_extensions
      @worker_states = {}.freeze
      @async_prefix = @worker_token = nil
    end
  end
end
