# frozen_string_literal: true

module MiniLean
  class Error < StandardError
    attr_reader :kind, :details, :context, :locals

    # 外側の infer に戻っても、失敗した最も内側の束縛を残す。
    # 項は共有し、スコープを抜けると変化する入れ物だけを複製する。
    def capture_context(context, locals)
      return if @context

      @context = context.dup.freeze
      @locals = locals.transform_values { |entry| entry.dup.freeze }.freeze
    end

    def initialize(message = nil, kind: :other, **details)
      @kind = kind
      @details = details
      super(message)
    end
  end

  module Diagnostics
    private

    def reject(kind, message, **details)
      raise Error.new(message, kind: kind, **details)
    end

    def mismatch(kind, term, expected, actual)
      reject(kind, "expected #{expected.inspect}, inferred #{actual.inspect}",
             term: term, expected: expected, actual: actual)
    end

    # 宣言に残った変数を検査する。深い項でも Ruby のスタックは使わない。
    # 自由変数を先に見つけても、未解決変数の有無を最後まで調べる。
    def validate_closed(name, term, inductive: false)
      stack = [[term, 0]]
      shallowest = {}.compare_by_identity
      free = loose = false
      reserved = false
      until stack.empty?
        node, depth = stack.pop
        # より浅い位置で検査済みなら、ここで新たに束縛から外れる変数はない。
        next if shallowest.key?(node) && shallowest[node] <= depth
        shallowest[node] = depth
        if inductive && (node.first == "const" || node.first == "proj")
          reference = node[1]
          reserved ||= reference == "_nested" || reference.start_with?("_nested.")
        end
        case node
        in ["mvar", _]
          reject(:declHasMVars, "metavariable in #{name}", name: name, term: term)
        in ["fvar", _] then free = true
        in ["var", Integer => i] then loose ||= i.negative? || i >= depth
        in ["app", f, x]
          stack << [x, depth] << [f, depth]
        in ["lam" | "pi", type, body]
          stack << [body, depth + 1] << [type, depth]
        in ["let", type, value, body]
          stack << [body, depth + 1] << [value, depth] << [type, depth]
        in ["proj", _, _, body]
          stack << [body, depth]
        in ["mdata", _, body]
          stack << [body, depth]
        else next
        end
      end
      reject(:declHasFVars, "free variable in #{name}", name: name, term: term) if free
      reject(:other, "loose bound variable in #{name}", name: name, term: term) if loose
      reject(:other, "reserved prefix _nested in #{name}", name: name, term: term) if reserved
    end
  end
end
