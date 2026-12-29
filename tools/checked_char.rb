# frozen_string_literal: true

require_relative "module_replay"
require_relative "../lib/char_terms"

module CheckedChar
  extend MiniLean::Terms
  module_function

  def compare(rows)
    replay = ModuleReplay.new(ModuleReplay.merge_modules(rows))
    roots = %w[Char.ofNat UInt32.toNat Or.elim And.right Nat.lt_trans]
    replay.run(roots: roots, compare_metadata: true).each do |name, (status, detail)|
      raise "#{name}: #{status} #{detail}" unless %w[checked generated].include?(status)
    end
    kernel = replay.checker
    terms = MiniLean::CharTerms
    predicate = lambda_of(const("Nat")) { |n| terms.valid(n) }
    pack = lambda_of(const("Nat")) do |n|
      lambda_of(terms.valid(n)) { |h| terms.pack(n, h) }
    end
    compare_definition(kernel, "Nat.isValidChar", predicate)
    compare_definition(kernel, "Char.ofNatAux", pack)
    convert = compare_definition(kernel, "Char.ofNat", terms.of_nat)

    # D800 は下側の区間に入らない。反射律ではこの不等式を証明できない。
    gap = nat(0xd800)
    begin
      kernel.theorem("MiniLean.invalidScalar", terms.low(gap), terms.prove_lt(gap, gap))
      raise "invalid scalar proof accepted"
    rescue MiniLean::Error => e
      raise unless e.kind == :appTypeMismatch && !kernel.find_constant("MiniLean.invalidScalar")
    end

    [0, 65, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, 2**32 + 65].each do |x|
      actual = app(convert, nat(x))
      expected = (0xd800..0xdfff).cover?(x) || x > 0x10ffff ? 0 : x
      raise "wrong scalar #{x}" unless kernel.equal_terms?(app(const("UInt32.toNat"), proj("Char", 0, actual)), nat(expected))
    end
    puts "CHAR matched 3 functions and 9 scalar values, rejected invalid proof"
  end

  def compare_definition(kernel, name, body)
    type = kernel.constant_info(name).type
    candidate = kernel.definition("MiniLean.#{name}", type, body)
    raise "#{name} differs" unless kernel.equal_terms?(candidate, const(name))
    candidate
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  CheckedChar.compare(ModuleReplay.export("Init.Prelude").first)
end
