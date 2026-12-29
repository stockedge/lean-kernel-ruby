# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class ExtensionTest < Minitest::Test
  def test_branches_share_history_but_not_later_changes
    a = MiniLean::EnvExtension.new(0, track_gen: true)
    b = MiniLean::EnvExtension.new(0, mode: :local, track_gen: true)
    base = MiniLean::Checker.new(extensions: [a, b])
    first = a.set_state(base, 1)
    left = a.set_state(first, 1)
    right = b.set_state(first, 2)
    assert_equal [0, 1, 2, 2], [base, first, left, right].map(&:tracked_gen)
    assert_equal [2, 0], [a.get_gen(left), b.get_gen(left)]
    assert_equal [1, 1], [a.get_gen(right), b.get_gen(right)]
    assert_equal 0, b.get_state(first)
    quiet = b.modify_state(right, bump_gen: false) { |n| n + 1 }
    assert_equal 3, b.get_state(quiet)
    assert_equal 2, quiet.tracked_gen
    assert_equal 1, b.get_gen(quiet)
  end

  def test_checked_environment_keeps_constants_and_synchronous_changes
    local = MiniLean::EnvExtension.new(0, track_gen: true)
    shared = MiniLean::EnvExtension.new(0, mode: :sync)
    base = MiniLean::Checker.new(extensions: [local, shared])
    branch = shared.set_state(local.set_state(base, 7), 9)
    added = branch.add_decl_core(:axiom, name: "A", type: base.sort(1))
    checked = added.to_kernel_env
    assert checked.contains_constant?("A")
    assert_equal [0, 9, 0], [local.get_state(checked), shared.get_state(checked), checked.tracked_gen]
    assert_equal [7, 9, 1], [local.get_state(added), shared.get_state(added), added.tracked_gen]
    assert_raises(MiniLean::Error) { shared.get_gen(added) }
    assert_raises(ArgumentError) { MiniLean::EnvExtension.new(0, mode: :sync, track_gen: true) }
    assert_raises(MiniLean::Error) { local.get_state(MiniLean::Checker.new) }
  end

  def test_mutable_inputs_cannot_change_saved_state
    data = { labels: [String.new("x")] }
    ext = MiniLean::EnvExtension.new(data, track_gen: true)
    base = MiniLean::Checker.new(extensions: [ext])
    data[:labels].first << "y"
    child = ext.set_state(base, data)
    data[:labels].clear
    assert_equal ["x"], ext.get_state(base)[:labels]
    assert_equal ["xy"], ext.get_state(child)[:labels]
    assert_raises(FrozenError) { ext.get_state(child)[:labels].clear }
    assert_raises(RuntimeError) { ext.modify_state(child) { raise "failed" } }
    assert_equal 1, child.tracked_gen
  end
end
