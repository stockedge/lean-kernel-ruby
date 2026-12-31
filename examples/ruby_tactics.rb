# frozen_string_literal: true

require_relative "../lib/tactics"

def main
  checker = MiniLean::Checker.new
  goal = checker.pi(
    checker.sort(1),
    checker.pi(checker.var(0), checker.var(1), name: "x"),
    name: "A"
  )
  proof_builder = MiniLean::Tactics::Proof.new(checker, goal)
  proof = proof_builder.run do
    intro("A")
    intro("x")
    user { |open_goal| open_goal.hypothesis("x") }
  end
  puts "Ruby kernel accepted identity: #{proof.inspect}"

  official = proof_builder.verify
  puts "Official Lean verification: #{official.status} (#{official.message})"

  bad_proof = MiniLean::Tactics::Proof.new(checker, goal)
  begin
    bad_proof.run do
      intro("A")
      intro("x")
      user { |_open_goal| checker.sort(0) }
    end
    abort "bad user tactic was accepted"
  rescue MiniLean::Error => error
    puts "Ruby kernel rejected bad tactic: #{error.kind}"
  end

  begin
    bad_proof.verify
    abort "official verification bypassed the local checker"
  rescue MiniLean::Tactics::Error => error
    puts "No official check without local acceptance: #{error.message}"
  end
end

main if $PROGRAM_NAME == __FILE__
