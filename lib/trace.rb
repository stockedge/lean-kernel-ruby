# frozen_string_literal: true

require "set"
require "stringio"

module MiniLean
  # Lean 4.37.1 と同じく、スレッドごとに設定を持ち、出力を作る前に
  # トレース用の Boolean オプションを調べる。
  module Trace
    THREAD_OPTIONS_KEY = :__mini_lean_trace_options
    EMPTY_OPTIONS = {}.freeze

    @registered = {}
    @inherited = Set.new
    @mutex = Mutex.new

    module_function

    def register_class(class_name, inherited: false, declaration_name: nil)
      name = normalize_name(class_name)
      raise ArgumentError, "trace class must not be empty" if name.empty?
      option_name = "trace.#{name}".freeze
      @mutex.synchronize do
        @registered[option_name] = { declaration_name: declaration_name, default: false }.freeze
        @inherited.add(option_name) if inherited
      end
      option_name
    end

    def registered?(class_name)
      @mutex.synchronize { @registered.key?("trace.#{normalize_name(class_name)}") }
    end

    # Lean.checkTraceOption と同じ判定。明示的な false は親の値を止める。
    # 継承は、問い合わせるクラス自身を登録した場合だけ有効になる。
    def enabled?(class_name, options: current_options)
      name = normalize_name(class_name)
      opts = normalize_options(options)
      return false unless opts.keys.any? { |key| key == "trace" || key.start_with?("trace.") }

      option = "trace.#{name}"
      loop do
        value = opts[option]
        return value if value == true || value == false

        parent = option.rpartition(".").first
        break if parent.empty? || !inherited_option?(option)
        option = parent
      end
      false
    end

    # C++ scope_trace_env と同じく、ブロックの間だけスレッド設定を差し替え、
    # 例外で抜けても ensure で元に戻す。
    def with_options(options)
      previous = Thread.current.thread_variable_get(THREAD_OPTIONS_KEY)
      Thread.current.thread_variable_set(THREAD_OPTIONS_KEY, normalize_options(options).freeze)
      yield
    ensure
      Thread.current.thread_variable_set(THREAD_OPTIONS_KEY, previous)
    end

    def current_options
      Thread.current.thread_variable_get(THREAD_OPTIONS_KEY) || EMPTY_OPTIONS
    end

    # 有効なときだけ本文を作る。tout のデストラクタと同じく、例外時も
    # 接頭辞と書き込み済みの部分を stderr に送る。
    def emit(class_name, io: $stderr)
      name = normalize_name(class_name)
      return false unless enabled?(name)

      output = StringIO.new
      output << "[#{name}] "
      begin
        yield output
      ensure
        io.write(output.string)
      end
      true
    end

    def normalize_name(value)
      value.is_a?(Symbol) ? value.to_s : value.to_str
    rescue NoMethodError
      raise TypeError, "trace class must be a String or Symbol"
    end
    private_class_method :normalize_name

    def normalize_options(options)
      raise TypeError, "trace options must be a Hash" unless options.is_a?(Hash)

      options.to_h do |key, value|
        name = key.is_a?(Symbol) ? key.to_s : key.to_str
        [name, value]
      rescue NoMethodError
        raise TypeError, "trace option names must be Strings or Symbols"
      end
    end
    private_class_method :normalize_options

    def inherited_option?(option)
      @mutex.synchronize { @inherited.include?(option) }
    end
    private_class_method :inherited_option?
  end
end
