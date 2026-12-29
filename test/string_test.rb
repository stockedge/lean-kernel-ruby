# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class StringTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
  end

  def test_literal_preserves_unicode_scalars_across_ruby_encodings
    text = "A\0🍵"
    bytes = text.b
    literal = string(bytes)
    assert_equal Encoding::BINARY, bytes.encoding
    bytes.clear
    assert_equal string(text), literal
    assert @k.kernel_is_def_eq?(literal, string(text.encode("UTF-16LE")))
    refute @k.kernel_is_def_eq?(string("é"), string("e\u0301"))
    assert_equal const("String"), MiniLean::Checker.new.kernel_check(literal)
  end

  def test_invalid_utf8_is_rejected_before_character_expansion
    ["\xff", "\xc0\x80", "\xed\xa0\x80", "\xf0\x9f"].each do |invalid|
      assert_raises(MiniLean::Error) { string(invalid.b) }
      assert_raises(MiniLean::Error) { @k.kernel_check(["str", invalid]) }
    end
    assert_raises(MiniLean::Error) { string("\x00".b.force_encoding("UTF-16LE")) }
  end

  def test_utf8_projections
    { "" => [], "A\0" => [65, 0], "あ🍵" => [227, 129, 130, 240, 159, 141, 181] }.each do |text, codes|
      s = string(text)
      bytes = proj("String", 0, s)
      evidence = proj("String", 1, s)
      assert @k.check(bytes, const("ByteArray"))
      assert @k.check(evidence, app(const("ByteArray.IsValidUTF8"), bytes))
      assert @k.check(@k.whnf(evidence), app(const("ByteArray.IsValidUTF8"), bytes))
      list = proj("Array", 0, proj("ByteArray", 0, bytes))
      codes.each do |code|
        head, fields = spine(@k.whnf(list))
        assert_equal const("List.cons", 0), head
        assert_equal nat(code), @k.whnf(app(const("UInt8.toNat"), fields[1]))
        list = fields.last
      end
      assert_equal app(const("List.nil", 0), const("UInt8")), @k.whnf(list)
    end
  end

  def test_validity_proof_must_match_bytes
    bytes = proj("String", 0, string("a"))
    wrong = proj("String", 1, string("b"))
    assert_raises(MiniLean::Error) { @k.infer(app(const("String.ofByteArray"), bytes, wrong)) }
  end
end
