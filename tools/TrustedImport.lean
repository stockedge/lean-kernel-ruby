import Lean.CoreM
open Lean

private def member (safety : DefinitionSafety) (value : Expr) : DefinitionVal :=
  { name := `Imported, levelParams := [], type := mkConst ``Nat, value,
    hints := .regular 1, safety }

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let n := mkConst ``Nat
  let zero := mkRawNatLit 0
  let invalid := member .unsafe n
  let valid := member .unsafe zero
  let cases : List (String × Declaration) := [
    ("axiom", .axiomDecl {name := `Imported, levelParams := [], type := zero, isUnsafe := false}),
    ("definition", .defnDecl (member .safe n)),
    ("theorem", .thmDecl {name := `Imported, levelParams := [], type := n, value := zero}),
    ("opaque", .opaqueDecl {name := `Imported, levelParams := [], type := n, value := n, isUnsafe := false}),
    ("empty", .mutualDefnDecl []),
    ("safe", .mutualDefnDecl [member .safe zero]),
    ("mutual", .mutualDefnDecl [invalid]),
    ("duplicate", .mutualDefnDecl [invalid, valid]),
    ("mixedSafety", .mutualDefnDecl [valid, { valid with name := `Next, safety := .partial }]),
    ("mixedLevels", .mutualDefnDecl [valid, { valid with name := `Next, levelParams := [`u] }]),
    ("validGroup", .mutualDefnDecl [valid, { valid with name := `Next, value := mkConst `Imported }]),
    ("inductive", .inductDecl [] 0 [⟨`Imported, zero, []⟩] false),
    ("validInductive", .inductDecl [] 0 [⟨`Imported, mkSort .one, []⟩] false),
    ("quotient", .quotDecl)]
  for (label, decl) in cases do
    let checked := env.addDeclCore 1000000 1000 decl none
    let trusted := env.addDeclWithoutChecking decl
    let lastZero := trusted.toOption.bind fun e => (e.find? `Imported).bind (·.value? true)
    IO.println s!"IMPORT {label} {checked.isOk} {trusted.isOk} {lastZero == some zero}"

#eval show IO Unit from do
  let empty ← mkEmptyEnvironment
  let env := empty.toKernelEnv
  IO.println s!"IMPORT missingEq {(env.addDeclCore 0 1000 .quotDecl none).isOk} {(env.addDeclWithoutChecking .quotDecl).isOk} false"

-- 定数表は新しい値に置き換わるが、import 元の module index は別表に残る。
#eval show CoreM Unit from do
  let env ← getEnv
  let name := `Nat.zero
  let before := env.find? name
  let owner := env.getModuleIdxFor? name
  let replacement := Declaration.axiomDecl {
    name, levelParams := [], type := mkConst ``Bool, isUnsafe := false}
  let .ok direct := env.toKernelEnv.addDeclWithoutChecking replacement | throwError "kernel overwrite failed"
  let .ok next := env.addDeclCore 0 1000 replacement none false | throwError "overwrite failed"
  let directAfter := direct.find? name
  let after := next.find? name
  let kernelAfter := next.toKernelEnv.find? name
  IO.println s!"OVERWRITE {before.isSome} {directAfter.any (·.type == mkConst ``Bool)} {owner == next.getModuleIdxFor? name}"
  IO.println s!"OVERWRITE_VIEW {after.any (·.type == mkConst ``Bool)} {kernelAfter.any (·.type == mkConst ``Bool)}"

-- 宣言内の直接参照と、既存の型を比較するための展開を分けて観察する。
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let n := mkConst ``Nat
  for (label, safety) in [("unsafe", DefinitionSafety.unsafe), ("partial", .partial)] do
    let ty := Declaration.defnDecl {
      name := `HiddenNat, levelParams := [], type := mkSort .one, value := n, hints := .regular 1, safety}
    let .ok env := base.addDeclCore 0 1000 ty none | throwError "alias rejected"
    let ax := Declaration.axiomDecl {name := `trustedX, levelParams := [], type := mkConst `HiddenNat, isUnsafe := false}
    let direct := env.addDeclCore 0 1000 ax none
    let .ok imported := env.addDeclWithoutChecking ax | throwError "import failed"
    let use := Declaration.defnDecl (member .safe (mkConst `trustedX))
    let checked := imported.addDeclCore 0 1000 use none
    IO.println s!"ACCESS {label} {direct.isOk} {checked.isOk}"
