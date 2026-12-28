# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module InfoProbe
  extend MiniLean::Terms
  module_function

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "ConstantInfo.lean"))
    abort output unless status.success?
    k = MiniLean::Prelude.new
    n = const("Nat")
    k.declare("SampleO", n, nat(1), opaque: true)
    k.theorem("SampleT", app(const("Eq", 1), n, nat(0), nat(0)), app(const("Eq.refl", 1), n, nat(0)))
    k.definition("SampleD", n, nat(2))
    rows = %w[SampleO SampleT SampleD Nat Nat.succ Nat.rec Quot Quot.sound].map do |name|
      c = k.constant_info(name)
      full = k.constant_info(name, include_opaque: true)
      "INFO #{name} #{c.kind} #{c.levels.size} #{!c.value.nil?} #{!full.value.nil?}"
    end
    official = output.lines.grep(/^INFO /).map(&:strip)
    abort "Lean: #{official - rows}, Ruby: #{rows - official}" unless rows == official
    puts rows
  end
end

InfoProbe.compare if $PROGRAM_NAME == __FILE__
