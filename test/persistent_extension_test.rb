# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/olean"

class PersistentExtensionTest < Minitest::Test
  def setup
    @notes = MiniLean::PersistentEnvExtension.new("Notes")
    @base = MiniLean::Checker.new(extensions: [@notes, MiniLean::EnvExtension.new(0)])
  end

  def test_registration
    other = MiniLean::PersistentEnvExtension.new("Notes")
    assert_raises(ArgumentError) { MiniLean::Checker.new(extensions: [@notes, other]) }
    assert_equal [@notes], @base.persistent_extensions
  end

  def test_branch_and_visibility
    data = { "items" => [nil, false, 1] }
    branch = @notes.add_entry(@base, data, visibility: :server)
    data["items"].clear
    assert_empty @notes.entries(@base)
    assert_equal [{ "items" => [nil, false, 1] }], @notes.entries(branch)
    rows = MiniLean::Olean.extension_rows(branch, include_imports: false)
    assert_equal [0, 1, 1], rows.values.map(&:length)
  end

  def test_invalid_records
    [{ key: 1 }, Float::NAN, Object.new].each do |value|
      assert_raises(ArgumentError) { @notes.add_entry(@base, value) }
    end
    assert_raises(ArgumentError) { @notes.add_entry(@base, nil, visibility: :unknown) }
  end
end
