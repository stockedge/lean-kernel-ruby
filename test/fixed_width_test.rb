# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class FixedWidthTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
  end

  def test_minimal_environment_exposes_which_lemma_it_assumes
    terms = MiniLean::BitVecTerms
    info = @k.constant_info("MiniLean.modPowBound")
    assert_equal :axiom, info.kind
    assert_equal terms.bound, info.type
    assert_equal terms.of_nat(const("MiniLean.modPowBound")), @k.constant_info("BitVec.ofNat").value
  end

  def test_wrap_and_bound
    [8, 16, 32, 64].each do |width|
      type = "UInt#{width}"
      limit = 2**width
      [0, limit - 1, limit, limit + 3].each do |x|
        value = app(const("#{type}.ofNat"), nat(x))
        fin = proj("BitVec", 0, proj(type, 0, value))
        assert @k.check(fin, app(const("Fin"), nat(limit)))
        assert_equal nat(x % limit), @k.whnf(proj("Fin", 0, fin))
        bound = app(const("Nat.lt"), nat(x % limit), nat(limit))
        assert @k.check(@k.whnf(proj("Fin", 1, fin)), bound)
      end
    end
  end

  def test_char_boundaries
    [0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, 2**32 + 65].each do |x|
      char = app(const("Char.ofNat"), nat(x))
      valid = x < 0xd800 || x.between?(0xe000, 0x10ffff)
      assert_equal nat(valid ? x : 0), @k.whnf(app(const("Char.toNat"), char))
      proof = app(const("Char.valid"), char)
      assert @k.check(@k.whnf(proof), @k.infer(proof))
    end
  end

  def test_character_proof_cannot_certify_a_surrogate
    refute @k.find_constant("MiniLean.scalar")
    refute @k.find_constant("MiniLean.scalarValid")
    point = nat(0xe000)
    terms = MiniLean::CharTerms
    bounds = app(const("And.intro"), terms.above_gap(point), terms.below_limit(point),
                 terms.prove_lt(nat(0xdfff), point), terms.prove_lt(point, nat(0x110000)))
    proof = app(const("Or.inr"), terms.low(point), terms.high(point), bounds)
    make = ->(n) { app(const("Char.mk"), app(const("UInt32.ofNat"), nat(n)), proof) }
    assert @k.check(make.call(0xe000), const("Char"))
    assert @k.check(app(const("Char.ofNatAux"), point, proof), const("Char"))
    refl = app(const("Eq.refl", 1), const("Bool"), const("Bool.true"))
    assert_raises(MiniLean::Error) { @k.infer(app(const("Char.ofNatAux"), point, refl)) }
    [0xd800, 0xdfff, 0x110000].each do |code|
      assert_raises(MiniLean::Error) { @k.infer(make.call(code)) }
    end
  end

  def test_reject_wrong_width
    bits = app(const("BitVec.ofNat"), nat(16), nat(1))
    assert_raises(MiniLean::Error) { @k.infer(app(const("UInt8.ofBitVec"), bits)) }
  end
end
