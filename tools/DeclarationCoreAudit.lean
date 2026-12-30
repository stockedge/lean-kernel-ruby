import Lean.CoreM

open Lean

private def mkAuditVal (name : Name) (safety : DefinitionSafety) (type value : Expr) : DefinitionVal :=
  { name, levelParams := [], type, value, hints := .regular 1, safety }

#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let z := mkConst ``Nat.zero
  let natFun := mkForall `x .default nat nat
  let selfBody (name : Name) := mkLambda `x .default nat (mkApp (mkConst name) (mkBVar 0))
  for (label, safety) in [("safeSelf", DefinitionSafety.safe), ("partialSelf", .partial), ("unsafeSelf", .unsafe)] do
    let decl := Declaration.defnDecl (mkAuditVal `AuditSelf safety natFun (selfBody `AuditSelf))
    IO.println s!"DECLCHECK {label} {(base.addDeclCore 0 1000 decl none).isOk}"
  let unsafeSortDecl := Declaration.axiomDecl {
    name := `AuditUnsafeSort, levelParams := [], type := mkSort .one, isUnsafe := true }
  let .ok withUnsafeSort := base.addDeclCore 0 1000 unsafeSortDecl none | throwError "seed rejected"
  let unsafeType := mkForall `x .default (mkConst `AuditUnsafeSort) (mkConst `AuditUnsafeSort)
  let identity := mkLambda `x .default (mkConst `AuditUnsafeSort) (mkBVar 0)
  for (label, safety) in [("safeUnsafeType", DefinitionSafety.safe), ("partialUnsafeType", .partial), ("unsafeUnsafeType", .unsafe)] do
    let decl := Declaration.defnDecl (mkAuditVal `AuditTypeUse safety unsafeType identity)
    IO.println s!"DECLCHECK {label} {(withUnsafeSort.addDeclCore 0 1000 decl none).isOk}"
  let empty := Declaration.mutualDefnDecl []
  let safeGroup := Declaration.mutualDefnDecl [mkAuditVal `AuditSafeMember .safe nat z]
  let unsafeGroup := Declaration.mutualDefnDecl [mkAuditVal `AuditUnsafeMember .unsafe nat z]
  let partialGroup := Declaration.mutualDefnDecl [mkAuditVal `AuditPartialMember .partial nat z]
  let duplicateGroup := Declaration.mutualDefnDecl [
    mkAuditVal `AuditDuplicateMember .unsafe nat z,
    mkAuditVal `AuditDuplicateMember .unsafe nat (mkRawNatLit 1)]
  IO.println s!"DECLCHECK mutualEmpty {(base.addDeclWithoutChecking empty).isOk}"
  IO.println s!"DECLCHECK mutualSafe {(base.addDeclWithoutChecking safeGroup).isOk}"
  IO.println s!"DECLCHECK mutualUnsafe {(base.addDeclWithoutChecking unsafeGroup).isOk}"
  IO.println s!"DECLCHECK mutualPartial {(base.addDeclWithoutChecking partialGroup).isOk}"
  IO.println s!"DECLCHECK mutualDuplicateChecked {(base.addDeclCore 0 1000 duplicateGroup none).isOk}"
  let .ok duplicateImported := base.addDeclWithoutChecking duplicateGroup | throwError "duplicate import rejected"
  let duplicateValue := duplicateImported.find? `AuditDuplicateMember |>.bind (·.value? true)
  IO.println s!"DECLCHECK mutualDuplicateImport {duplicateValue == some (mkRawNatLit 1)}"
  let original := base.addDeclCore 0 1000 (Declaration.axiomDecl {
    name := `AuditCollision, levelParams := [], type := nat, isUnsafe := false}) none
  let .ok original := original | throwError "collision seed rejected"
  let checkedCollision := original.addDeclCore 0 1000 (Declaration.axiomDecl {
    name := `AuditCollision, levelParams := [], type := mkConst ``Bool, isUnsafe := false}) none
  let .ok replaced := original.addDeclWithoutChecking (Declaration.axiomDecl {
    name := `AuditCollision, levelParams := [], type := mkConst ``Bool, isUnsafe := false})
    | throwError "unchecked collision rejected"
  IO.println s!"DECLCHECK collisionChecked {checkedCollision.isOk}"
  IO.println s!"DECLCHECK collisionImport {(replaced.find? `AuditCollision).any (·.type == mkConst ``Bool)}"
  IO.println s!"DECLCHECK collisionPersistent {(original.find? `AuditCollision).any (·.type == nat)}"
