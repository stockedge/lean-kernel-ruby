# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class BuiltinTypeTest < Minitest::Test
  def checker = (@checker ||= MiniLean::Prelude.new)

  def telescope(term)
    result = []
    while term.first == "pi"
      result << [term[3] || "_", term[4] || "default"]
      term = term[2]
    end
    result
  end

  def test_builtin_binder_names_and_information
    expected = {
      "Nat.succ" => [["n", "default"]],
      "Nat.add" => [["a._@._internal._hyg.0", "default"], ["a._@._internal._hyg.0", "default"]],
      "Eq" => [["α", "implicit"], ["a._@._internal._hyg.0", "default"], ["a._@._internal._hyg.0", "default"]],
      "Eq.refl" => [["α", "implicit"], ["a", "default"]],
      "List" => [["α", "default"]],
      "List.nil" => [["α", "implicit"]],
      "List.cons" => [["α", "implicit"], ["head", "default"], ["tail", "default"]],
      "Subtype" => [["α", "implicit"], ["p", "default"]],
      "Subtype.mk" => [["α", "implicit"], ["p", "implicit"], ["val", "default"], ["property", "default"]],
      "Quot" => [["α", "implicit"], ["r", "default"]],
      "Quot.mk" => [["α", "implicit"], ["r", "default"], ["a", "default"]],
      "String.ofList" => [["data", "default"]],
      "Char.ofNat" => [["n", "default"]]
    }
    expected.each do |name, binders|
      assert_equal binders, telescope(checker.find_constant(name).type), name
    end
    assert_equal [:u_1], checker.find_constant("Eq").levels
    assert_equal [:u], checker.find_constant("List").levels
  end

  def test_builtin_definition_hints_and_safety
    { "Nat.add" => 1, "String.ofList" => 14, "Char.ofNat" => 7 }.each do |name, hint|
      info = checker.find_constant(name)
      assert_equal :definition, info.kind, name
      assert_equal :safe, info.safety, name
      assert_equal hint, info.details.fetch(:hint), name
      refute_nil info.value, name
    end
  end
end
