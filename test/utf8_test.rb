# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/utf8_probe"

class Utf8Test < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @char = const("Char")
    @chars = app(const("List", 0), @char)
  end

  def test_literal_validity_proof_structure
    expected = (0..2).flat_map { |i| ["VALID #{i} true", "EXPLICIT #{i} true true"] }
    assert_equal expected, Utf8Probe.literal_proofs(@k)
  end

  def test_literal_conversion_does_not_fall_through_to_structure_eta
    assert_equal ["STRREC literal true false", "STRREC explicit false true",
                  "STRREC ctor false true"], Utf8Probe.string_recursors
    assert_equal ["STRDEF 0 true", "STRDEF 1 true", "STRDEF 2 true"],
                 Utf8Probe.defined_string_recursors(@k)
  end

  def test_literal_projection_needs_the_environment_definition
    error = assert_raises(MiniLean::Error) do
      MiniLean::Checker.new.whnf(proj("String", 0, string("a")))
    end
    assert_equal :unknownConstant, error.kind
    assert_equal "String.ofList", error.details.fetch(:name)
  end

  def test_unresolved_tail_is_preserved
    @k.assuming(@chars) do |xs|
      [0, 127, 128, 2047, 2048, 0xd7ff, 0xe000, 65535, 65536, 0x1f375, 0x10ffff].each do |code|
        assert_equal [true, true, code.chr(Encoding::UTF_8).bytes], Utf8Probe.observe(@k, code, xs)
      end
      [0xd800, 0xdfff, 0x110000].each do |invalid|
        assert_equal [true, true, [0]], Utf8Probe.observe(@k, invalid, xs)
      end
    end
  end

  def test_unknown_character_retains_a_typed_branch
    assert_equal "UTF8OPEN 5 Bool.rec Bool.Reflects ite List.cons Decidable.decide Decidable.reflects_decide",
                 Utf8Probe.open_character(@k)
    @k.assuming(@char) do |c|
      bytes = @k.whnf(app(const("String.utf8EncodeChar"), c))
      assert_equal const("Bool.rec", 1), spine(bytes).first
      assert @k.check(bytes, app(const("List", 0), const("UInt8")))
    end
  end

  def test_decision_produces_a_proof_for_the_selected_branch
    [[0, 0], [0, 2], [3, 0], [3, 2], [3, 3], [3, 4]].each do |x, y|
      p = app(const("Nat.le"), nat(x), nat(y))
      dec = app(const("Nat.decLe"), nat(x), nat(y))
      proof = app(const("Decidable.reflects_decide"), p, dec)
      neg = app(const("Not"), p)
      assert @k.check(proof, x <= y ? p : neg)
      choice = app(const("dite", 1), const("Nat"), p, dec, lam(p, nat(1)), lam(neg, nat(0)))
      assert @k.check(choice, const("Nat"))
      assert_equal nat(x <= y ? 1 : 0), @k.whnf(choice)
    end
  end

  def test_unknown_list_still_has_a_validity_proof
    @k.assuming(@chars) do |xs|
      value = app(const("String.ofList"), xs)
      encoded = app(const("List.utf8Encode"), xs)
      assert @k.equal_terms?(proj("String", 0, value), encoded)
      proof = @k.whnf(proj("String", 1, value))
      assert @k.check(proof, app(const("ByteArray.IsValidUTF8"), encoded))
    end
  end
end
