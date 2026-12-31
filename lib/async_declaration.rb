# frozen_string_literal: true

module MiniLean
  # 一つの宣言に対する公開窓口。型だけを受け取った読者は、本体を待つ必要がない。
  class AsyncDeclaration
    Signature = Data.define(:name, :levels, :type)
    attr_reader :name, :kind, :worker

    def initialize(name, kind, worker, parent)
      @name, @kind, @worker, @parent = name, kind, worker, parent
      @lock = Mutex.new
      @changed = ConditionVariable.new
      @published = {}
    end

    def find_async(requested_name) = (self if requested_name == name)
    def signature = await(:signature)
    def constant_info = await(:constant)
    def exported_constant_info = await(:exported_constant)
    def value = await(:checked)

    def ready?(stage)
      @lock.synchronize { @published.key?(stage) }
    end

    def commit_signature(name:, type:, levels: [])
      raise Error, "unexpected declaration name" unless name == @name
      params, term = worker.send(:declaration_snapshot, [levels, type])
      publish(:signature, Signature.new(@name, params, term))
    end

    def commit_const(env, info: nil)
      info = validate_const(env, info: info)

      # 読者が型や本体を書き換えて、ほかの読者の結果を変えないようにする。
      fields = worker.send(:declaration_snapshot, info.to_h)
      frozen_info = Environment::ConstantInfo.new(**fields).freeze
      published = publish(:constant, frozen_info)
      raise Error, "different constant already published" unless published == frozen_info
      published
    end

    # 公開情報の検査前に、private info の名前・種類・型・宇宙引数を確かめる。
    # Lean の commitConst と同じく、失敗時は signature だけが先行公開される。
    def validate_const(env, info: nil)
      verify_worker(env)
      info ||= env.find_constant(name)
      raise Error, "missing declaration: #{name}" unless info
      raise TypeError, "expected constant info" unless info.is_a?(Environment::ConstantInfo)
      raise Error, "unexpected declaration name" unless info.name == name

      announced = commit_signature(name: name, levels: info.levels, type: info.type)
      raise Error, "unexpected declaration kind" unless info.kind == kind
      raise Error, "unexpected universe parameters" unless info.levels == announced.levels
      unless Levels.same_tree?(Terms.structure(info.type), Terms.structure(announced.type))
        raise Error, "unexpected declaration type"
      end
      info
    end

    def commit_exported_constant_info(info)
      raise TypeError, "expected exported constant info" unless info.is_a?(Environment::ConstantInfo)
      fields = worker.send(:declaration_snapshot, info.to_h)
      publish(:exported_constant, Environment::ConstantInfo.new(**fields).freeze)
    end

    def commit_check_env(env)
      commit_const(env) unless ready?(:constant)
      joined = env.dup
      joined.send(:finish_worker, @parent, name)
      publish(:checked, joined)
    end

    # 高水準の入口では、型を先に渡してから作業用の枝で宣言全体を検査する。
    def start(**data, &prepare)
      start_after(nil, **data, &prepare)
    end

    def start_after(previous, **data, &prepare)
      input = worker.send(:declaration_snapshot, data)
      Thread.new do
        Thread.current.report_on_exception = false
        begin
          commit_signature(name: name, type: input.fetch(:type), levels: input.fetch(:levels, []))
          # 型の公開は先行ジョブを待たない。本体の検査には先行ジョブが
          # 登録した宣言と検査済みの拡張状態が必要になる。
          if previous
            @worker = previous.value.dup
            @worker.send(:enter_worker, name)
          end
          prepared = prepare ? prepare.call(worker) : worker
          verify_worker(prepared)
          done = prepared.add_decl_core(kind, name: name, **input)
          commit_check_env(done)
        ensure
          fail_pending($! || Error.new("worker stopped")) unless ready?(:checked)
        end
      end
    end

    # 手動で段階を進める場合も、未公開の結果を待つ読者を起こせる。
    def fail_pending(error)
      @lock.synchronize do
        @failure ||= error
        @changed.broadcast
      end
    end

    private

    def verify_worker(env)
      unless env.is_a?(Checker) && env.send(:worker_token).equal?(worker.send(:worker_token))
        raise Error, "expected environment from this worker"
      end
    end

    def publish(stage, result)
      @lock.synchronize do
        raise @failure if @failure
        @published[stage] ||= result
        @changed.broadcast
        @published.fetch(stage)
      end
    end

    def await(stage)
      @lock.synchronize do
        until @published.key?(stage)
          raise @failure if @failure
          @changed.wait(@lock)
        end
        @published.fetch(stage)
      end
    end
  end
end
