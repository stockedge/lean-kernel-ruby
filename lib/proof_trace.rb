# frozen_string_literal: true

require_relative "tactics"

module MiniLean
  # Presents immutable tactic events without exposing local-token object IDs.
  class ProofTrace
    def render(events)
      return "tactic script の状態イベントはありません。" if events.empty?

      lines = ["証明状態の変化"]
      events.each_with_index do |event, index|
        lines << "#{index + 1}. #{event.fetch(:command)}"
        lines.concat(render_goal("開始時", event.fetch(:before)))
        if event[:error]
          lines << "   command error: #{event[:error]}"
        elsif event[:after]
          lines.concat(render_goal("終了時", event[:after]))
        else
          lines << "   候補項を設定: Proof#run の Ruby checker 検査待ち"
        end
      end
      lines.join("\n")
    end

    private

    def render_goal(label, goal)
      names = local_names(goal.hypotheses)
      rows = ["   #{label}:"]
      goal.hypotheses.each do |hypothesis|
        rows << "     #{hypothesis_label(hypothesis, names)} : #{format_term(hypothesis.type, names)}"
      end
      rows << "     ⊢ #{format_term(goal.type, names)}"
      rows
    end

    def local_names(hypotheses)
      counts = hypotheses.each_with_object(Hash.new(0)) { |hypothesis, result| result[hypothesis.name] += 1 }
      seen = Hash.new(0)
      hypotheses.each_with_object({}) do |hypothesis, result|
        token = hypothesis.term
        next unless token.is_a?(Array) && token.first == "local"

        ordinal = seen[hypothesis.name]
        seen[hypothesis.name] += 1
        label = if counts[hypothesis.name] == 1
          hypothesis.name
        elsif ordinal.zero?
          "#{hypothesis.name} (内側)"
        else
          "#{hypothesis.name} (外側#{ordinal == 1 ? "" : ordinal})"
        end
        result[token[1]] = label
      end
    end

    def hypothesis_label(hypothesis, names)
      token = hypothesis.term
      return hypothesis.name unless token.is_a?(Array) && token.first == "local"

      names.fetch(token[1], hypothesis.name)
    end

    def format_term(term, locals, binders = [])
      return term.inspect unless term.is_a?(Array)

      case term.first
      when "sort"
        level = term[1]
        level == 0 ? "Prop" : level == 1 ? "Type" : "Sort #{format_level(level)}"
      when "var" then binders.fetch(term[1]) { "var(#{term[1]})" }
      when "local" then locals.fetch(term[1], "local")
      when "const" then term[1]
      when "nat" then term[1].to_s
      when "str" then term[1].inspect
      when "app" then "#{parenthesize(format_term(term[1], locals, binders))} #{parenthesize(format_term(term[2], locals, binders))}"
      when "pi", "lam" then render_binder(term, locals, binders)
      when "let"
        name = term[4].to_s.empty? ? "x" : term[4].to_s
        type = format_term(term[1], locals, binders)
        value = format_term(term[2], locals, binders)
        body = format_term(term[3], locals, [name, *binders])
        "let #{name} : #{type} := #{value}; #{body}"
      when "mdata" then format_term(term[2], locals, binders)
      else "<#{term.first}>"
      end
    end

    def render_binder(term, locals, binders)
      name = term[3].is_a?(String) && !term[3].empty? ? term[3] : "x"
      domain = format_term(term[1], locals, binders)
      body = format_term(term[2], locals, [name, *binders])
      term.first == "pi" ? "∀ (#{name} : #{domain}), #{body}" : "fun (#{name} : #{domain}) => #{body}"
    end

    def format_level(level)
      case level
      in [:succ, inner] then "#{format_level(inner)}+1"
      in [:max, left, right] then "max #{format_level(left)} #{format_level(right)}"
      in [:imax, left, right] then "imax #{format_level(left)} #{format_level(right)}"
      in Symbol then level.to_s
      in Integer then level.to_s
      else level.inspect
      end
    end

    def parenthesize(text)
      text.match?(/\A[A-Za-z0-9_.'?]+\z/) ? text : "(#{text})"
    end
  end
end
