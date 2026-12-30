# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/declaration_add_probe"

class DeclarationAddPlacementTest < Minitest::Test
  def test_ruby_declaration_add_statuses_match_fixed_boundaries
    rows = DeclarationAddProbe.ruby_rows

    assert_equal 300, rows.size
    assert_equal :ok, rows.fetch("axiom-sort-1")
    assert_equal :timeout, rows.fetch("axiom-pi-2")
    assert_equal :ok, rows.fetch("axiom-pi-3")
    assert_equal :error, rows.fetch("axiom-not-sort-2")
    assert_equal :timeout, rows.fetch("definition-invalid-9")
    assert_equal :error, rows.fetch("definition-invalid-10")
    assert_equal :timeout, rows.fetch("theorem-valid-19")
    assert_equal :ok, rows.fetch("theorem-valid-20")
    assert_equal :timeout, rows.fetch("inductive-valid-26")
    assert_equal :ok, rows.fetch("inductive-valid-27")
    assert_equal :interrupted, rows.fetch("axiom-valid-cancelled")
    assert_equal :error, rows.fetch("axiom-loose-cancelled")
    assert_equal :error, rows.fetch("axiom-duplicate-cancelled")
  end

end
