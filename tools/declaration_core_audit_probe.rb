# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DeclarationCoreAuditProbe
  extend MiniLean::Terms
  module_function

  def rows
    base = MiniLean::Prelude.new
    nat = const("Nat")
    nat_fun = pi(nat, nat, name: "x")
    self_body = lam(nat, app(const("AuditSelf"), var(0)), name: "x")
    result = %i[safe partial unsafe].map do |safety|
      accepted = begin
        base.add_decl_core(:definition, name: "AuditSelf", type: nat_fun, value: self_body, safety: safety)
        true
      rescue MiniLean::Error
        false
      end
      "DECLCHECK #{safety}Self #{accepted}"
    end

    with_unsafe_sort = base.add_decl_core(:axiom, name: "AuditUnsafeSort", type: sort(1), safety: :unsafe)
    unsafe_type = pi(const("AuditUnsafeSort"), const("AuditUnsafeSort"), name: "x")
    identity = lam(const("AuditUnsafeSort"), var(0), name: "x")
    %i[safe partial unsafe].each do |safety|
      accepted = begin
        with_unsafe_sort.add_decl_core(:definition, name: "AuditTypeUse", type: unsafe_type,
                                       value: identity, safety: safety)
        true
      rescue MiniLean::Error
        false
      end
      result << "DECLCHECK #{safety}UnsafeType #{accepted}"
    end

    z = const("Nat.zero")
    result << "DECLCHECK mutualEmpty #{attempt { base.add_decl_without_checking(:mutual, members: []) }}"
    safe_member = { name: "AuditSafeMember", safety: :safe, type: nat, value: z }
    result << "DECLCHECK mutualSafe #{attempt { base.add_decl_without_checking(:mutual, members: [safe_member]) }}"
    unsafe_member = safe_member.merge(name: "AuditUnsafeMember", safety: :unsafe)
    partial_member = safe_member.merge(name: "AuditPartialMember", safety: :partial)
    result << "DECLCHECK mutualUnsafe #{attempt { base.add_decl_without_checking(:mutual, members: [unsafe_member]) }}"
    result << "DECLCHECK mutualPartial #{attempt { base.add_decl_without_checking(:mutual, members: [partial_member]) }}"
    first = unsafe_member.merge(name: "AuditDuplicateMember", value: z)
    second = first.merge(value: nat(1))
    result << "DECLCHECK mutualDuplicateChecked #{attempt { base.add_decl_core(:mutual, members: [first, second]) }}"
    duplicate_import = base.add_decl_without_checking(:mutual, members: [first, second])
    result << "DECLCHECK mutualDuplicateImport #{duplicate_import.find_constant('AuditDuplicateMember').value == nat(1)}"

    collision_seed = base.add_decl_core(:axiom, name: "AuditCollision", type: nat)
    replacement = { name: "AuditCollision", type: const("Bool") }
    result << "DECLCHECK collisionChecked #{attempt { collision_seed.add_decl_core(:axiom, **replacement) }}"
    collision_import = collision_seed.add_decl_without_checking(:axiom, **replacement)
    result << "DECLCHECK collisionImport #{collision_import.find_constant('AuditCollision').type == const('Bool')}"
    result << "DECLCHECK collisionPersistent #{collision_seed.find_constant('AuditCollision').type == nat}"
    result
  end

  def attempt
    yield
    true
  rescue MiniLean::Error
    false
  end

  def compare
    output, status = Open3.capture2e("lean", File.join(__dir__, "DeclarationCoreAudit.lean"))
    raise "official declaration audit failed: #{output}" unless status.success?
    official = output.lines.grep(/^DECLCHECK /).map(&:strip)
    ruby = rows
    raise "Lean/Ruby declaration mismatch\nLean: #{official}\nRuby: #{ruby}" unless official == ruby
    ruby.each { |row| puts row }
  end
end

DeclarationCoreAuditProbe.compare if $PROGRAM_NAME == __FILE__
