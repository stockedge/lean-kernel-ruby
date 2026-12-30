# frozen_string_literal: true

require "open3"
require_relative "../lib/checker"

module StringMinimalProbe
  extend MiniLean::Terms
  module_function

  def environment(of_list: :typed)
    k = MiniLean::Checker.new
    nat = const("Nat")
    char = const("Char")
    k.polymorphic("Nat", [], sort(1))
    k.polymorphic("Char", [], sort(1))
    list_element_type = sort(MiniLean::Levels.succ(:u))
    k.polymorphic("List", [:u], pi(list_element_type, list_element_type))
    list = const("List", :u)
    k.polymorphic("List.nil", [:u], pi(list_element_type, app(list, var(0)), info: :implicit))
    k.polymorphic("List.cons", [:u],
                  pi(list_element_type, pi(var(0), pi(app(list, var(1)), app(list, var(2)))), info: :implicit))
    k.polymorphic("Char.ofNat", [], pi(nat, char))
    k.polymorphic("String", [], sort(1))
    case of_list
    when :typed then k.polymorphic("String.ofList", [], pi(app(const("List", 0), char), const("String")))
    when :partial then k.polymorphic("String.ofList", [], pi(nat, const("String")))
    end
    k
  end

  def chars(text)
    text.codepoints.reverse_each.reduce(app(const("List.nil", 0), const("Char"))) do |tail, codepoint|
      item = app(const("Char.ofNat"), nat(codepoint))
      app(const("List.cons", 0), const("Char"), item, tail)
    end
  end

  def row(label, checker, left, right)
    left_type = checker.kernel_check(left)
    right_type = checker.kernel_check(right)
    same_types = checker.kernel_is_def_eq?(left_type, right_type)
    forward = checker.kernel_is_def_eq?(left, right)
    reverse = checker.kernel_is_def_eq?(right, left)
    "STRMIN #{label} true true #{same_types} #{forward} #{reverse}"
  end

  def ruby_rows
    k = environment
    rows = ["", "A", "茶🍵"].each_with_index.map do |text, i|
      row("same-#{i.zero? ? 0 : text.length}", k, string(text), app(const("String.ofList"), chars(text)))
    end
    rows << row("different", k, string("🍵"), app(const("String.ofList"), chars("茶")))

    missing = MiniLean::Checker.new
    missing.polymorphic("String", [], sort(1))
    missing.polymorphic("unknownString", [], const("String"))
    rows << row("missing-neutral", missing, string(""), const("unknownString"))

    partial = environment(of_list: :partial)
    rows << row("partial-signature", partial, string(""), app(const("String.ofList"), nat(0)))
    rows
  end

  def compare!
    output, status = Open3.capture2e("lean", File.join(__dir__, "StringMinimal.lean"))
    raise "official Lean String probe failed: #{output}" unless status.success?
    official = output.lines.grep(/^STRMIN /).map(&:strip)
    actual = ruby_rows
    raise "minimal String kernel mismatch: Lean #{official.inspect}; Ruby #{actual.inspect}" unless official == actual
    puts "公式 Lean 4.37.1 minimal String 検査と Ruby が一致: #{actual.length}件"
    true
  end
end

StringMinimalProbe.compare! if $PROGRAM_NAME == __FILE__
