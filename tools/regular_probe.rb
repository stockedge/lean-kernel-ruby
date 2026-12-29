# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module RegularProbe
  extend MiniLean::Terms
  module_function

  def cases(counts = [16, 256, 512, 1024])
    k = MiniLean::Prelude.new
    n = const("Nat")
    { "passNat" => var(0), "ignoreNat" => nat(0) }.flat_map do |name, body|
      k.definition(name, pi(n, n), lam(n, body), hint: 1)
      fn = const(name)
      counts.flat_map do |count|
        wrap = ->(base) { count.times.reduce(base) { |term, _| app(fn, term) } }
        left = wrap.call(nat(0))
        { same: const("Nat.zero"), different: nat(1) }.map do |label, rhs|
          answer = k.kernel_is_def_eq?(left, wrap.call(rhs))
          "CALL #{name} #{count} #{label} #{answer}"
        end
      end
    end
  end

  def compare
    out, status = Open3.capture2e("lean", File.join(__dir__, "Regular.lean"))
    abort out unless status.success?
    official = out.lines.grep(/^CALL /).map(&:strip)
    actual = cases
    abort "Lean #{official - actual} Ruby #{actual - official}" unless official == actual
    puts actual
  end
end

RegularProbe.compare if $PROGRAM_NAME == __FILE__
