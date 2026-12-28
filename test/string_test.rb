# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class StringTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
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
