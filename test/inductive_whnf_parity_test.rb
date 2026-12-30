# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"

class InductiveWhnfParityTest < Minitest::Test
  def test_major_constructor_projection_and_stuck_projection_match_lean
    output, status = Open3.capture2e(RbConfig.ruby, "tools/inductive_whnf_parity_probe.rb")
    assert status.success?, output
    assert_includes output, "IWHNF major-projection true"
    assert_includes output, "IWHNF stuck-projection true"
    assert_includes output, "IWHNF eta true"
    assert_includes output, "IWHNF stuck true"
  end
end
