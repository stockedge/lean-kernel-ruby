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
    @k.assuming(@char) do |c|
      bytes = @k.whnf(app(const("String.utf8EncodeChar"), c))
      assert_equal const("Bool.rec", 1), spine(bytes).first
      assert @k.check(bytes, app(const("List", 0), const("UInt8")))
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
