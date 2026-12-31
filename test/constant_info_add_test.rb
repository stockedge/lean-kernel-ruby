# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/constant_info_add_probe"

class ConstantInfoAddTest < Minitest::Test
  def test_ruby_direct_info_add_accepts_all_kinds_and_unchecked_payloads
    rows = ConstantInfoAddProbe.ruby_rows
    malformed = ConstantInfoAddProbe.malformed_rows

    assert_equal 8, rows.size
    assert_equal 2, malformed.size
    assert rows.values.all?
    assert malformed.values.all?
  end

  def test_native_environment_add_constant_info_matches_ruby
    skip "set MINILEAN_NATIVE_PROBES=1 to run the native probe" unless ENV["MINILEAN_NATIVE_PROBES"] == "1"
    skip "native declaration probe has not been built from current sources" unless ConstantInfoAddProbe.native_ready?

    native = ConstantInfoAddProbe.native_rows
    ruby = ConstantInfoAddProbe.ruby_rows

    assert_equal ruby, native
    assert native.values.all?
  end
end
