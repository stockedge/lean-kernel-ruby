# frozen_string_literal: true

require_relative "module_replay"
require_relative "../lib/bitvec_terms"

module CheckedBitVec
  extend MiniLean::Terms
  module_function

  def build(rows)
    replay = ModuleReplay.new(ModuleReplay.merge_modules(rows))
    roots = %w[BitVec.ofNat Nat.mod_lt Nat.pow_pos Nat.zero_lt_succ]
    results = replay.run(roots: roots, compare_metadata: true)
    results.each do |name, (status, detail)|
      raise "#{name}: #{status} #{detail}" unless %w[checked generated].include?(status)
    end

    kernel = replay.checker
    terms = MiniLean::BitVecTerms
    lemma = kernel.theorem("MiniLean.modPowBound", terms.bound, terms.proof)
    type = kernel.constant_info("BitVec.ofNat").type
    kernel.definition("MiniLean.ofNat", type, terms.of_nat(lemma))
    kernel
  end

  def compare(rows)
    kernel = build(rows)
    unless kernel.equal_terms?(const("MiniLean.ofNat"), const("BitVec.ofNat"))
      raise "conversion functions differ"
    end
    # 証明を丸ごと入れ替えても受理するなら、型検査になっていない。
    begin
      kernel.theorem("MiniLean.invalidBound", MiniLean::BitVecTerms.bound, const("Nat.pow_pos"))
      raise "wrong proof accepted"
    rescue MiniLean::Error => e
      raise unless e.kind == :declTypeMismatch && !kernel.find_constant("MiniLean.invalidBound")
    end
    [0, 1, 8, 16, 32, 64].each do |width|
      limit = 2**width
      [0, limit - 1, limit, limit + 3].each do |x|
        actual = app(const("MiniLean.ofNat"), nat(width), nat(x))
        expected = app(const("BitVec.ofNat"), nat(width), nat(x))
        raise "mismatch at #{width}, #{x}" unless kernel.equal_terms?(actual, expected)
      end
    end
    puts "BITVEC checked bound, rejected invalid proof, matched functions and 24 conversions"
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  CheckedBitVec.compare(ModuleReplay.export("Init.Prelude").first)
end
