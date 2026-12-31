# frozen_string_literal: true

require_relative "../lib/learning_repl"

repl = MiniLean::LearningRepl.new
repl.register_macro("identity", arity: 1) do |type|
  [:lam, "x", type, [:name, "x"]]
end
repl.run(prompt: false)
