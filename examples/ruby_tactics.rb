# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../lib/tactics"

module LeanSurface
  module_function

  def render(term, binders = [])
    case term
    in ["sort", Integer => level]
      level.zero? ? "Prop" : level == 1 ? "Type" : "Sort #{level}"
    in ["var", Integer => index]
      binders.fetch(binders.length - index - 1) { raise "loose variable #{index}" }
    in ["const", String => name, []]
      name
    in ["app", _, _]
      "(#{render(term[1], binders)}) (#{render(term[2], binders)})"
    in ["pi", domain, body, *metadata]
      name = binder_name(metadata, binders.length)
      "(∀ (#{name} : #{render(domain, binders)}), #{render(body, [*binders, name])})"
    in ["lam", domain, body, *metadata]
      name = binder_name(metadata, binders.length)
      "(fun (#{name} : #{render(domain, binders)}) => #{render(body, [*binders, name])})"
    else
      raise "Lean example renderer does not support #{term.inspect}"
    end
  end

  def binder_name(metadata, index)
    candidate = metadata.first
    name = candidate.respond_to?(:to_s) && !candidate.to_s.empty? ? candidate.to_s : "x#{index}"
    raise "unsafe Lean binder name: #{name.inspect}" unless name.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
    name
  end
end

def main
  project = File.expand_path("..", __dir__)
  checker = MiniLean::Checker.new
  goal = checker.pi(
    checker.sort(1),
    checker.pi(checker.var(0), checker.var(1), name: "x"),
    name: "A"
  )
  registry = MiniLean::Tactics::Registry.default
  proof = MiniLean::Tactics::Proof.new(checker, goal, tactics: registry).run do
    intro("A")
    intro("x")
    user { |open_goal| open_goal.hypothesis("x") }
  end
  puts "Ruby kernel accepted identity: #{proof.inspect}"

  begin
    MiniLean::Tactics::Proof.new(checker, goal).run do
      intro("A")
      intro("x")
      user { |_open_goal| checker.sort(0) }
    end
    abort "bad user tactic was accepted"
  rescue MiniLean::Error => error
    puts "Ruby kernel rejected bad tactic: #{error.kind}"
  end

  lean_file = <<~LEAN
    import Lean

    def rubyIdentity : #{LeanSurface.render(goal)} := #{LeanSurface.render(proof)}
    #check rubyIdentity
  LEAN
  Dir.mktmpdir("ruby-tactics-") do |directory|
    path = File.join(directory, "Identity.lean")
    File.write(path, lean_file, encoding: "UTF-8")
    output, status = Open3.capture2e("lean", path, chdir: project)
    raise "official Lean rejected the exported Ruby proof:\n#{output}" unless status.success?
    puts "Official Lean rechecked the same rendered proof: #{output.lines.grep(/rubyIdentity/).last&.strip}"
  end
end

main if $PROGRAM_NAME == __FILE__
