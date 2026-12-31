# frozen_string_literal: true

require_relative "../lib/elaboration"

include MiniLean::Terms
checker = MiniLean::Checker.new
checker.declare("A", sort(0))
checker.declare("a", const("A"))
checker.declare(
  "identity",
  pi(sort(0), pi(var(0), var(1)), info: :implicit),
  lam(sort(0), lam(var(0), var(0)), info: :implicit)
)

elaborator = MiniLean::Elaborator.new(checker)
term, type = elaborator.elaborate([:app, [:name, "identity"], [:name, "a"]])
puts "term: #{term.inspect}"
puts "type: #{type.inspect}"
