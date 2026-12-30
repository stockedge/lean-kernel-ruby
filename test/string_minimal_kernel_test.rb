# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"
require_relative "../lib/prelude"

class StringMinimalKernelTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @minimal = MiniLean::Checker.new
    nat = const("Nat")
    char = const("Char")
    @minimal.polymorphic("Nat", [], sort(1))
    @minimal.polymorphic("Char", [], sort(1))
    list_element_type = sort(MiniLean::Levels.succ(:u))
    @minimal.polymorphic("List", [:u], pi(list_element_type, list_element_type))
    list = const("List", :u)
    nil_type = pi(list_element_type, app(list, var(0)), info: :implicit)
    cons_type = pi(list_element_type, pi(var(0), pi(app(list, var(1)), app(list, var(2)))), info: :implicit)
    @minimal.polymorphic("List.nil", [:u], nil_type)
    @minimal.polymorphic("List.cons", [:u], cons_type)
    @minimal.polymorphic("Char.ofNat", [], pi(nat, char))
    chars = app(const("List", 0), char)
    @minimal.polymorphic("String", [], sort(1))
    @minimal.polymorphic("String.ofList", [], pi(chars, const("String")))
    @chars = chars
  end

  def test_minimal_string_mk_is_the_literal_expansion_target
    ["", "A", "茶🍵"].each do |text|
      literal = string(text)
      chars = text.codepoints.reverse_each.reduce(app(const("List.nil", 0), const("Char"))) do |tail, codepoint|
        item = app(const("Char.ofNat"), nat(codepoint))
        app(const("List.cons", 0), const("Char"), item, tail)
      end
      constructor = app(const("String.ofList"), chars)

      assert_equal const("String"), @minimal.kernel_check(literal), text.inspect
      assert_equal const("String"), @minimal.kernel_check(constructor), text.inspect
      assert @minimal.kernel_is_def_eq?(literal, constructor), text.inspect
      assert @minimal.kernel_is_def_eq?(constructor, literal), text.inspect
    end
  end

  def test_neutral_terms_and_missing_or_misdeclared_of_list
    unknown = @minimal.polymorphic("unknownString", [], const("String"))
    @minimal.assuming(@chars) do |xs|
      neutral_call = app(const("String.ofList"), xs)
      assert_equal const("String"), @minimal.kernel_check(neutral_call)
      refute @minimal.kernel_is_def_eq?(string("茶🍵"), neutral_call)
      refute @minimal.kernel_is_def_eq?(neutral_call, string("茶🍵"))
    end
    refute @minimal.kernel_is_def_eq?(string("茶🍵"), unknown)

    missing = MiniLean::Checker.new
    missing.polymorphic("String", [], sort(1))
    missing.polymorphic("unknownString", [], const("String"))
    assert_equal const("String"), missing.kernel_check(string(""))
    refute missing.kernel_is_def_eq?(string(""), const("unknownString"))

    partial = MiniLean::Checker.new
    partial.polymorphic("Nat", [], sort(1))
    partial.polymorphic("Char", [], sort(1))
    list_element_type = sort(MiniLean::Levels.succ(:u))
    partial.polymorphic("List", [:u], pi(list_element_type, list_element_type))
    list = const("List", :u)
    partial.polymorphic("List.nil", [:u], pi(list_element_type, app(list, var(0)), info: :implicit))
    partial.polymorphic("List.cons", [:u],
                        pi(list_element_type, pi(var(0), pi(app(list, var(1)), app(list, var(2)))), info: :implicit))
    partial.polymorphic("Char.ofNat", [], pi(const("Nat"), const("Char")))
    partial.polymorphic("String", [], sort(1))
    partial.polymorphic("String.ofList", [], pi(const("Nat"), const("String")))
    malformed = app(const("String.ofList"), nat(0))
    assert_equal const("String"), partial.kernel_check(malformed)
    refute partial.kernel_is_def_eq?(string(""), malformed)
  end

  def test_string_structure_eta_reconstructs_a_neutral_value
    kernel = MiniLean::Prelude.new
    neutral = kernel.declare("unknownString", const("String"))
    rebuilt = app(const("String.ofByteArray"), proj("String", 0, neutral), proj("String", 1, neutral))

    assert_equal const("String"), kernel.kernel_check(rebuilt)
    assert kernel.kernel_is_def_eq?(neutral, rebuilt)
    assert kernel.kernel_is_def_eq?(rebuilt, neutral)
    refute kernel.kernel_is_def_eq?(neutral, string(""))
  end
end
