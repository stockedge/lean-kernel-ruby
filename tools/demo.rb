require_relative "../lib/prelude"

include MiniLean::Terms
checker = MiniLean::Prelude.new
identity = lam(sort(1), lam(var(0), var(0)))
specialized = app(identity, const("Nat"))
call = app(specialized, nat(7))

[identity, specialized, call].each do |term|
  puts "term  #{term.inspect}"
  puts "type  #{checker.infer(term).inspect}"
  puts "whnf  #{checker.whnf(term).inspect}", ""
end
