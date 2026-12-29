# frozen_string_literal: true

module MiniLean
  # 登録したオブジェクト自身が拡張の識別子。同じ初期値を持つ拡張も区別する。
  class EnvExtension
    attr_reader :mode

    def initialize(initial, mode: :main_only, track_gen: false)
      raise ArgumentError, "unknown extension mode" unless %i[main_only local sync].include?(mode)
      raise ArgumentError, "sync extensions cannot track generations" if mode == :sync && track_gen

      @mode = mode
      @track_gen = track_gen
      @initial = snapshot(initial)
      freeze
    end

    Entry = Data.define(:state, :generation)

    def initial_entry = Entry.new(@initial, @track_gen ? 0 : nil)
    def get_state(env) = env.extension_entry(self).state

    def get_gen(env)
      env.extension_entry(self).generation || raise(Error, "extension does not track generations")
    end

    def set_state(env, value)
      modify_state(env) { value }
    end

    def modify_state(env, bump_gen: true)
      old = env.extension_entry(self)
      state = snapshot(yield old.state)
      generation = old.generation
      generation += 1 if generation && bump_gen
      env.extend_environment do |branch|
        branch.send(:write_extension, self, Entry.new(state, generation))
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
    def extension_entry(extension)
      @extensions.fetch(extension) { raise Error, "extension not registered in this environment" }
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

    def register_extensions(extensions)
      @extensions = extensions.to_h { |extension| [extension, extension.initial_entry] }.freeze
      @checked_extensions = @extensions
    end

    def write_extension(extension, entry)
      @extensions = @extensions.merge(extension => entry).freeze
      if extension.mode == :sync
        @checked_extensions = @checked_extensions.merge(extension => entry).freeze
      end
    end

    def restore_checked_extensions
      @extensions = @checked_extensions
    end
  end
end
