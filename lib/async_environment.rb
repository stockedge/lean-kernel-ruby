# frozen_string_literal: true

module MiniLean
  # 検査途中の名前を扱う窓口。型を公表しただけの宣言を Checker へ登録しない。
  class AsyncEnvironment
    # 参照する側には、作業側の commit_* や fail_pending を公開しない。
    class Pending
      attr_reader :kind

      def initialize(job, kind = job.kind, low_level: false, public_view: false)
        @job = job
        @kind = kind
        @low_level = low_level
        @public_view = public_view
      end

      def name = @job.name
      def signature = @job.signature

      def constant_info
        if @low_level
          return @job.constant_info unless @public_view
          if kind == :axiom && @job.kind == :theorem
            signature = @job.signature
            return Environment::ConstantInfo.new(name: name, kind: :axiom, type: signature.type,
                                                  levels: signature.levels, safety: :safe,
                                                  details: {}.freeze).freeze
          end
          return @job.exported_constant_info
        end
        return @job.constant_info if kind == @job.kind

        # 定理は必ず safe なので、型だけで公開用の公理を作れる。
        # 定義や opaque は本体側の安全性情報が届くまで待つ。
        # Lean.AddDecl は safe 以外の定義を unsafe 公理として公開する。
        # partial 定義も対象で、定理の公開公理は常に safe。
        signature = @job.signature
        unsafe = @job.kind != :theorem && @job.constant_info.safety != :safe
        Environment::ConstantInfo.new(name: name, kind: :axiom, type: signature.type,
                                      levels: signature.levels, safety: unsafe ? :unsafe : :safe,
                                      details: {}.freeze).freeze
      end

      def ready?(stage)
        if @low_level
          return @job.ready?(:signature) if @public_view && stage == :constant && kind == :axiom && @job.kind == :theorem
          return @job.ready?(:exported_constant) if @public_view && stage == :constant
        end
        if stage == :constant && kind == :axiom && @job.kind == :theorem
          return @job.ready?(:signature)
        end
        @job.ready?(stage)
      end
    end

    # Lean.Environment.addConstAsync の戻り値に対応する段階的な登録結果。
    # exported_kind は低水準 API のため ConstantInfo の全種類を受け取る。
    class AddConstAsyncResult
      attr_reader :main_env, :async_env, :name, :kind, :exported_kind

      def initialize(job, main_env, exported_kind)
        @job = job
        @main_env = main_env
        @async_env = job.worker
        @name = job.name
        @kind = job.kind
        @exported_kind = exported_kind
      end

      def commit_signature(name:, type:, levels: [])
        @job.commit_signature(name: name, type: type, levels: levels)
      end

      def exported_constant_info = @job.exported_constant_info

      def commit_const(env, info: nil, exported_info: nil)
        # 公開側の型情報を先に調べ、失敗したときは内部の完成情報をまだ公開しない。
        # Lean 側も署名不一致では定数 promise を解決せず、署名段階だけを残す。
        private_info = @job.validate_const(env, info: info)
        public_info = exported_info || private_info
        validate_exported_signature(private_info, public_info)
        private_info = @job.commit_const(env, info: private_info)
        @job.commit_exported_constant_info(public_info)
        private_info
      end

      def commit_check_env(env)
        @job.commit_check_env(env)
        @job.commit_exported_constant_info(@job.constant_info) unless @job.ready?(:exported_constant)
        @job.value
      end

      def fail_pending(error)
        @job.fail_pending(error)
      end

      private

      def validate_exported_signature(private_info, public_info)
        unless public_info.is_a?(Environment::ConstantInfo) &&
               public_info.name == private_info.name && public_info.levels == private_info.levels &&
               Terms.expr_equal?(public_info.type, private_info.type)
          raise Error, "exported constant has different signature"
        end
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

    # Lean の低水準 addConstAsync 相当。宣言の検査や commit は呼び出し側が行う。
    # exported_kind は任意の ConstantInfo 種別で、公開情報は commit_const に渡せる。
    def add_const_async(kind, name:, exported_kind: kind)
      allowed_kinds = %i[axiom definition theorem opaque quotient inductive constructor recursor]
      raise Error, "unknown declaration kind: #{kind}" unless allowed_kinds.include?(kind)
      unless exported_kind.nil? || allowed_kinds.include?(exported_kind)
        raise Error, "unknown exported kind: #{exported_kind}"
      end
      raise Error, "duplicate: #{name}" if @pending.key?(name) || @base.contains_constant?(name)

      job = @base.begin_async_declaration(kind, name: name)
      branch = dup
      branch.send(:append, job, exported_kind, low_level: true)
      AddConstAsyncResult.new(job, branch, exported_kind)
    end

    private

    def visible_declarations = exporting? ? @public : @pending

    def append(job, exported_kind, low_level: false)
      @pending = @pending.merge(job.name => Pending.new(job, job.kind, low_level: low_level)).freeze
      @public = @public.merge(job.name => Pending.new(job, exported_kind, low_level: low_level,
                                                       public_view: low_level)).freeze if exported_kind
      @last = job
    end
  end
end
