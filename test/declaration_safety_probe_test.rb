# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/declaration_safety_probe"

class DeclarationSafetyProbeTest < Minitest::Test
  def test_add_decl_core_safety_and_group_behavior_match_lean
    output, = capture_io { DeclarationSafetyProbe.run! }

    assert_includes output, "DECLADD partial_self false [false] [false]"
    assert_includes output, "DECLADD mutual_partial_self true [false] [true]"
    assert_includes output, "DECLADD mutual_unsafe_pair true [false, false] [true, true]"
    assert_includes output, "DECLADD mutual_mixed false [false, false] [false, false]"
    assert_includes output, "DECLADD mutual_bad_body false [false, false] [false, false]"
    assert_includes output, "DECLADD unsafe_opaque_uses_unsafe_axiom false [false] [false]"
  end
end
