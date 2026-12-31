# frozen_string_literal: true

module MiniLean
  # 検査途中の名前を扱う窓口。型を公表しただけの宣言を Checker へ登録しない。
  class AsyncEnvironment
    # 参照する側には、作業側の commit_* や fail_pending を公開しない。
    class Pending
      attr_reader :kind

      def initialize(job, kind = job.kind)
        @job = job
        @kind = kind
      end

      def name = @job.name
      def signature = @job.signature

      def constant_info
        return @job.constant_info if kind == @job.kind

        # 定理は必ず safe なので、型だけで公開用の公理を作れる。
        # 定義や opaque は本体側の安全性情報が届くまで待つ。
        # Lean.AddDecl は safe 以外の定義を unsafe 公理として公開する。
        # partial 定義も対象で、定理の公開公理は常に safe。
        unsafe = @job.kind != :theorem && @job.constant_info.safety != :safe
        Environment::ConstantInfo.new(name: name, kind: :axiom, type: signature.type,
                                      levels: signature.levels, safety: unsafe ? :unsafe : :safe,
                                      details: {}.freeze).freeze
      end

      def ready?(stage)
        if stage == :constant && kind == :axiom && @job.kind == :theorem
          return @job.ready?(:signature)
        end
        @job.ready?(stage)
      end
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

    def initialize(checker, module_mode: false)
      @base = checker.dup
      @pending = {}.freeze
      @public = {}.freeze
      @module_mode = module_mode
      @exporting = false
      @last = nil
    end

    def exporting? = @exporting

    def set_exporting(flag)
      return self unless @module_mode && flag != @exporting

      branch = dup
      branch.instance_variable_set(:@exporting, flag)
      branch
    end

    def contains_constant?(name)
      return true if visible_declarations.key?(name)
      exporting? ? @base.exported_constant?(name) : @base.contains_constant?(name)
    end

    def find_async(name)
      return visible_declarations.fetch(name) if visible_declarations.key?(name)

      info = exporting? ? @base.find_exported_constant(name) : @base.find_constant(name)
      Checked.new(info) if info
    end

    def find_constant(name) = find_async(name)&.constant_info

    # 先行する全宣言は最後の検査結果に含まれる。元の枝と別の表を返す。
    def to_kernel_env
      (@last ? @last.value : @base).to_kernel_env
    end

    def add_decl_async(kind, name:, exported_kind: kind, **data, &prepare)
      # 非公開の名前もカーネルでは予約済み。
      raise Error, "duplicate: #{name}" if @pending.key?(name) || @base.contains_constant?(name)
      unless exported_kind.nil? || exported_kind == kind || exported_kind == :axiom
        raise Error, "unsupported exported kind: #{exported_kind}"
      end

      job = @base.begin_async_declaration(kind, name: name)
      job.start_after(@last, **data, &prepare)
      branch = dup
      branch.send(:append, job, exported_kind)
      branch
    end

    private

    def visible_declarations = exporting? ? @public : @pending

    def append(job, exported_kind)
      @pending = @pending.merge(job.name => Pending.new(job)).freeze
      @public = @public.merge(job.name => Pending.new(job, exported_kind)).freeze if exported_kind
      @last = job
    end
  end
end
