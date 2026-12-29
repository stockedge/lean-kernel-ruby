# frozen_string_literal: true

module MiniLean
  # 検査途中の名前を扱う窓口。型を公表しただけの宣言を Checker へ登録しない。
  class AsyncEnvironment
    # 参照する側には、作業側の commit_* や fail_pending を公開しない。
    class Pending
      def initialize(job)
        @job = job
      end

      def name = @job.name
      def kind = @job.kind
      def signature = @job.signature
      def constant_info = @job.constant_info
      def ready?(stage) = @job.ready?(stage)
    end

    class Checked
      def initialize(info)
        @info = info
      end

      def name = @info.name
      def kind = @info.kind
      def signature = AsyncDeclaration::Signature.new(name, @info.levels, @info.type)
      def constant_info = @info
      def ready?(stage) = %i[signature constant checked].include?(stage)
    end

    def initialize(checker)
      @base = checker.dup
      @pending = {}.freeze
      @last = nil
    end

    def contains_constant?(name)
      @pending.key?(name) || @base.contains_constant?(name)
    end

    def find_async(name)
      return @pending.fetch(name) if @pending.key?(name)

      info = @base.find_constant(name)
      Checked.new(info) if info
    end

    def find_constant(name) = find_async(name)&.constant_info

    # 先行する全宣言は最後の検査結果に含まれる。元の枝と別の表を返す。
    def to_kernel_env
      (@last ? @last.value : @base).to_kernel_env
    end

    def add_decl_async(kind, name:, **data, &prepare)
      raise Error, "duplicate: #{name}" if contains_constant?(name)

      job = @base.begin_async_declaration(kind, name: name)
      job.start_after(@last, **data, &prepare)
      branch = dup
      branch.send(:append, job)
      branch
    end

    private

    def append(job)
      @pending = @pending.merge(job.name => Pending.new(job)).freeze
      @last = job
    end
  end
end
