# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/local_context_binding_probe"

class LocalContextBindingTest < Minitest::Test
  def test_dead_let_flags_and_dependent_binder_abstraction_match_lean
    assert_output(/LocalContext binding parity: 12 Lean rows matched/) do
      LocalContextBindingProbe.compare
    end
  end
end
