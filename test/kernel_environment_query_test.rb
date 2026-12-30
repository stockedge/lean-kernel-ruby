# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class KernelEnvironmentQueryTest < Minitest::Test
  include MiniLean::Terms

  def test_queries_match_official_kernel_categories
    env = MiniLean::Prelude.new

    assert env.constructor?("Nat.zero")
    assert env.constructor?("Nat.succ")
    refute env.constructor?("Nat.add")
    refute env.constructor?("missing")

    assert env.safe_definition?("Nat.add")
    refute env.safe_definition?("Nat.zero")
    refute env.safe_definition?("Nat.rec")
    refute env.safe_definition?("missing")
  end

  def test_safety_query_excludes_opaque_unsafe_partial_and_theorem_declarations
    env = MiniLean::Prelude.new
    n = const("Nat")
    env.definition("safeLocal", n, const("Nat.zero"))
    env.definition("unsafeLocal", n, const("Nat.zero"), safety: :unsafe)
    env.definition("partialLocal", n, const("Nat.zero"), safety: :partial)
    env.add_decl_core(:opaque, name: "opaqueLocal", type: n, value: const("Nat.zero"))
    truth = const("Eq", 1)
    proposition = app(truth, n, const("Nat.zero"), const("Nat.zero"))
    env.theorem("proofLocal", proposition, app(const("Eq.refl", 1), n, const("Nat.zero")))

    assert env.safe_definition?("safeLocal")
    %w[unsafeLocal partialLocal opaqueLocal proofLocal].each do |name|
      refute env.safe_definition?(name), name
    end
    refute env.constructor?("safeLocal")
  end
end
