# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/declaration_core_audit_probe"

class DeclarationCoreAuditTest < Minitest::Test
  def test_recursive_safety_and_mutual_registration_match_official_lean
    assert_equal [
      "DECLCHECK safeSelf false",
      "DECLCHECK partialSelf false",
      "DECLCHECK unsafeSelf true",
      "DECLCHECK safeUnsafeType false",
      "DECLCHECK partialUnsafeType false",
      "DECLCHECK unsafeUnsafeType true",
      "DECLCHECK mutualEmpty false",
      "DECLCHECK mutualSafe false",
      "DECLCHECK mutualUnsafe true",
      "DECLCHECK mutualPartial true",
      "DECLCHECK mutualDuplicateChecked false",
      "DECLCHECK mutualDuplicateImport true",
      "DECLCHECK collisionChecked false",
      "DECLCHECK collisionImport true",
      "DECLCHECK collisionPersistent true"
    ], DeclarationCoreAuditProbe.rows
  end
end
