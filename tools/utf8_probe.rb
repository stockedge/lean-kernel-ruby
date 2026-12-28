# frozen_string_literal: true

require "open3"
require "json"
require_relative "../lib/prelude"

module Utf8Probe
  extend MiniLean::Terms
  module_function

  def data(bytes) = proj("Array", 0, proj("ByteArray", 0, bytes))

  def observe(k, code, xs)
    char = app(const("Char.ofNat"), nat(code))
    chars = app(const("List.cons", 0), const("Char"), char, xs)
    value = app(const("String.ofList"), chars)
    k.check(value, const("String"))
    head, fields = spine(k.whnf(value))
    record = head == const("String.ofByteArray") && fields.size == 2
    tail = data(proj("String", 0, value))
    bytes = []
    4.times do
      ctor, args = spine(k.whnf(tail))
      break unless ctor == const("List.cons", 0)
      byte = k.whnf(app(const("UInt8.toNat"), args.fetch(1)))
      raise "not a byte" unless byte.first == "nat"
      bytes << byte.last
      tail = args.fetch(2)
    end
    expected_tail = data(app(const("List.utf8Encode"), xs))
    [record, k.equal_terms?(tail, expected_tail), bytes]
  end

  def compare
    out, status = Open3.capture2e("lean", "tools/Utf8.lean")
    abort out unless status.success?
    rows = out.lines.grep(/^UTF8 /)
    abort "incomplete UTF-8 checks" unless rows.size == 13
    k = MiniLean::Prelude.new
    k.assuming(app(const("List", 0), const("Char"))) do |xs|
      rows.each do |line|
        _, code, record, same, bytes = line.split
        result = observe(k, Integer(code), xs)
        expected = [record == "true", same == "true", JSON.parse(bytes)]
        abort "#{line.strip} Ruby #{result.inspect}" unless result == expected
        puts line
      end
    end
  end
end

Utf8Probe.compare if $PROGRAM_NAME == __FILE__
