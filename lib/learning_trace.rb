# frozen_string_literal: true

module MiniLean
  # A block-scoped, opt-in observer for real checker inference and reduction calls.
  class LearningTrace
    attr_reader :events

    def initialize
      @events = []
      @stack = []
      @next_id = 0
    end

    def around(operation, input)
      id = (@next_id += 1)
      parent = @stack.last
      @events << { event: :start, id: id, parent_id: parent, operation: operation,
                   input: input.inspect }.freeze
      @stack << id
      begin
        result = yield
        @events << { event: :result, id: id, parent_id: parent, operation: operation,
                     output: result.inspect }.freeze
        result
      rescue Exception => error # rubocop:disable Lint/RescueException -- record then re-raise unchanged
        @events << { event: :error, id: id, parent_id: parent, operation: operation,
                     error_class: error.class.name, message: error.message }.freeze
        raise
      ensure
        popped = @stack.pop
        raise "learning trace stack corrupted" unless popped == id
      end
    end

    def step(rule, input, output)
      @events << { event: :step, id: (@next_id += 1), parent_id: @stack.last,
                   operation: :whnf, rule: rule, input: input.inspect,
                   output: output.inspect }.freeze
    end

    def render_japanese
      starts = @events.select { |event| event[:event] == :start }.to_h { |event| [event[:id], event] }
      endings = @events.reject { |event| event[:event] == :start }.to_h { |event| [event[:id], event] }
      children = Hash.new { |hash, key| hash[key] = [] }
      starts.each_value { |event| children[event[:parent_id]] << event }
      event_order = @events.each_with_index.to_h { |event, index| [event.object_id, index] }
      lines = ["推論・簡約の実行木"]
      render_node = nil
      render_nodes = lambda do |nodes, prefix|
        nodes.each_with_index do |start, index|
          last = index == nodes.length - 1
          render_node.call(start, prefix, last)
        end
      end
      render_node = lambda do |start, prefix, last|
          branch = last ? "└─ " : "├─ "
          ending = endings[start[:id]]
          label = start[:operation] == :infer ? "型推論" : "弱頭簡約"
          status = ending && ending[:event] == :error ? "失敗: #{ending[:error_class]}: #{ending[:message]}" : "結果: #{ending&.dig(:output)}"
          lines << "#{prefix}#{branch}#{label} #{start[:input]}"
          child_prefix = prefix + (last ? "   " : "│  ")
          events = children[start[:id]] + @events.select { |event| event[:event] == :step && event[:parent_id] == start[:id] }
          events.sort_by! { |event| event_order.fetch(event.object_id) }
          events.each_with_index do |event, index|
            event_last = index == events.length - 1
            if event[:event] == :start
              render_node.call(event, child_prefix, event_last)
            else
              step_branch = event_last ? "└─" : "├─"
              lines << "#{child_prefix}#{step_branch} ↳ #{event[:rule]}: #{event[:input]} → #{event[:output]}"
            end
          end
          lines << "#{child_prefix}  #{status}"
      end
      render_nodes.call(children[nil], "")
      lines.join("\n")
    end
  end

  module LearningTraceHooks
    def with_learning_trace
      previous = @learning_trace
      recorder = LearningTrace.new
      @learning_trace = recorder
      yield recorder
    ensure
      @learning_trace = previous
    end

    def infer(term, context = [])
      return super unless @learning_trace

      @learning_trace.around(:infer, term) { super }
    end

    def whnf(term, ctx = [])
      return super unless @learning_trace

      @learning_trace.around(:whnf, term) { super }
    end
  end
end
