# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class CheckerSurfaceTest < Minitest::Test
  def setup
    @kernel = MiniLean::Checker.new
    nat = ["const", "Nat", []]
    @kernel.declare("Nat", ["sort", 1])
    @kernel.declare("Nat.zero", nat)
    @kernel.declare("Nat.succ", ["pi", nat, nat])
    @kernel.declare("True", ["sort", 0])
    @kernel.declare("True.intro", ["const", "True", []])
  end

  def test_check_variants_distinguish_ignored_and_declared_level_parameters
    term = ["sort", :u]
    assert_equal ["sort", [:succ, :u]], @kernel.kernel_check(term)
    assert_equal ["sort", [:succ, :u]], @kernel.kernel_check_with_level_params(term, [:u])
    assert_raises(MiniLean::Error) { @kernel.kernel_check_with_level_params(term, []) }
    assert_raises(MiniLean::Error) { @kernel.kernel_check_with_level_params(term, [:v]) }
  end

  def test_is_prop_uses_normalized_universe_zero
    @kernel.declare("ImaxProp", ["sort", [:imax, 1, 0]])
    @kernel.declare("P", ["sort", 0])
    assert @kernel.kernel_is_prop?(["const", "P", []])
    assert @kernel.kernel_is_prop?(["const", "ImaxProp", []])
    refute @kernel.kernel_is_prop?(["const", "Nat", []])
    # is_prop は項の型が Sort かを調べる API。Nat.zero の型 Nat 自体は Sort ではない。
    assert_raises(MiniLean::Error) { @kernel.kernel_is_prop?(["const", "Nat.zero", []]) }
  end

  def test_ensure_sort_returns_the_whnf_sort_and_rejects_other_terms
    @kernel.declare("SortAlias", ["sort", 1], ["sort", 0], hint: 1)
    assert_equal ["sort", 0], @kernel.kernel_ensure_sort(["sort", 0])
    assert_equal ["sort", 0], @kernel.kernel_ensure_sort(["const", "SortAlias", []])
    assert_raises(MiniLean::Error) { @kernel.kernel_ensure_sort(["const", "Nat", []]) }
  end
end
