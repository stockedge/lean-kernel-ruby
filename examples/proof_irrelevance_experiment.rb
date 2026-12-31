# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../lib/no_proof_irrelevance_experiment"

def add_proposition_and_proofs(checker)
  proposition = checker.declare("P", checker.sort(0))
  first = checker.declare("h1", proposition)
  second = checker.declare("h2", proposition)
  [first, second, proposition]
end

def main
  project = File.expand_path("..", __dir__)
  baseline = MiniLean::Checker.new
  experimental = MiniLean::Experiments::NoProofIrrelevanceChecker.new
  first, second, proposition = add_proposition_and_proofs(baseline)
  exp_first, exp_second, exp_proposition = add_proposition_and_proofs(experimental)

  puts "standard checker: #{baseline.equal_terms?(first, second)}"
  puts "experiment checker: #{experimental.equal_terms?(exp_first, exp_second)}"
  puts "experiment still checks each proof: #{experimental.check(exp_first, exp_proposition) && experimental.check(exp_second, exp_proposition)}"
  puts "standard checker remains unchanged: #{baseline.equal_terms?(first, second)}"

  source = <<~LEAN
    axiom P : Prop
    axiom h1 : P
    axiom h2 : P
    example : h1 = h2 := rfl
    #check h1
  LEAN
  Dir.mktmpdir("proof-irrelevance-") do |directory|
    path = File.join(directory, "ProofIrrelevance.lean")
    File.write(path, source, encoding: "UTF-8")
    output, status = Open3.capture2e("lean", path, chdir: project)
    raise "official Lean rejected the baseline proposition proof:\n#{output}" unless status.success?
    puts "official Lean accepts equality of the two proofs: #{output.lines.grep(/h1/).last&.strip}"
  end
end

main if $PROGRAM_NAME == __FILE__
