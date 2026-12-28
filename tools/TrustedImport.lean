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
