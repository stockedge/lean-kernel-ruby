# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module NatSizeProbe
  extend MiniLean::Terms
  module_function

  def compare
    [8, 16].each do |bytes|
      output, status = Open3.capture2e({ "LEAN_NAT_MAX_SIZE" => bytes.to_s }, "lean", "tools/NatSize.lean")
      abort output unless status.success?
      rows = output.lines.grep(/^SIZE /)
      abort "missing Nat size probes" unless rows.size == 17

      checker = MiniLean::Prelude.new(nat_max_bytes: bytes)
      rows.each do |line|
        _, op, a, b, expected = line.split
        actual = accepted?(checker, op, nat(Integer(a)), nat(Integer(b)))
        abort "#{bytes} bytes #{line.strip} Ruby #{actual}" unless actual.to_s == expected
      end
      puts "SIZE #{bytes} bytes #{rows.size} cases"
    end
  end

  def accepted?(checker, op, a, b)
    if op == "literal"
      checker.infer(a)
    else
      checker.equal_terms?(app(const(op), a, b), nat(3))
    end
    true
  rescue MiniLean::Error => e
    raise unless e.message.match?(/LEAN_NAT_MAX_SIZE|count exceeds UInt32/)
    false
  end
end
