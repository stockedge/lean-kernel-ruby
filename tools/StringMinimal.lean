import Lean.CoreM

open Lean

private def mkAxiom (name : Name) (levels : List Name) (type : Expr) : Declaration :=
  .axiomDecl { name, levelParams := levels, type, isUnsafe := false }

private def add (env : Environment) (decl : Declaration) : IO Environment := do
  match env.addDeclCore 1000 1000 decl none with
  | .ok next => pure next
  | .error _ => throw <| IO.userError "failed to add declaration"

private def makeEnv (ofListMode : Nat) : IO Environment := do
  let mut env ← mkEmptyEnvironment
  let u := Level.param `u
  let sortU := mkSort (.succ u)
  let listType := mkForall `α .implicit sortU sortU
  let list := mkConst `List [u]
  let nilType := mkForall `α .implicit sortU (mkApp list (mkBVar 0))
  let consType := mkForall `α .implicit sortU <|
    mkForall `head .default (mkBVar 0) <|
      mkForall `tail .default (mkApp list (mkBVar 1)) (mkApp list (mkBVar 2))
  let stringType := mkSort .one
  let char := mkConst `Char
  let chars := mkApp (mkConst `List [.zero]) char
  for decl in [
    mkAxiom `Nat [] stringType,
    mkAxiom `Char [] stringType,
    mkAxiom `List [`u] listType,
    mkAxiom `List.nil [`u] nilType,
    mkAxiom `List.cons [`u] consType,
    mkAxiom `Char.ofNat [] (mkForall `n .default (mkConst `Nat) char),
    mkAxiom `String [] stringType,
    mkAxiom `unknownString [] (mkConst `String)
  ] do
    env ← add env decl
  if ofListMode == 1 then
    env ← add env <| mkAxiom `String.ofList [] (mkForall `data .default chars (mkConst `String))
  else if ofListMode == 2 then
    env ← add env <| mkAxiom `String.ofList [] (mkForall `data .default (mkConst `Nat) (mkConst `String))
  pure env

private def charsOf (text : String) : Expr := Id.run do
  let char := mkConst `Char
  let mut result := mkApp (mkConst `List.nil [.zero]) char
  for c in text.toList.reverse do
    let item := mkApp (mkConst `Char.ofNat) (mkRawNatLit c.toNat)
    result := mkApp3 (mkConst `List.cons [.zero]) char item result
  return result

private def checkRow (label : String) (env : Environment) (left right : Expr) : IO Unit := do
  let .ok leftType := Kernel.check env {} left | throw <| IO.userError s!"left check failed: {label}"
  let .ok rightType := Kernel.check env {} right | throw <| IO.userError s!"right check failed: {label}"
  let .ok sameTypes := Kernel.isDefEq env {} leftType rightType | throw <| IO.userError s!"type comparison failed: {label}"
  let .ok forward := Kernel.isDefEq env {} left right | throw <| IO.userError s!"forward comparison failed: {label}"
  let .ok reverse := Kernel.isDefEq env {} right left | throw <| IO.userError s!"reverse comparison failed: {label}"
  IO.println s!"STRMIN {label} true true {sameTypes} {forward} {reverse}"

unsafe def main : IO Unit := do
  let env ← makeEnv 1
  for text in ["", "A", "茶🍵"] do
    let literal := mkStrLit text
    let explicit := mkApp (mkConst `String.ofList) (charsOf text)
    checkRow s!"same-{text.length}" env literal explicit
  let wrong := mkApp (mkConst `String.ofList) (charsOf "茶")
  checkRow "different" env (mkStrLit "🍵") wrong

  let missing ← makeEnv 0
  checkRow "missing-neutral" missing (mkStrLit "") (mkConst `unknownString)

  let partialEnv ← makeEnv 2
  checkRow "partial-signature" partialEnv (mkStrLit "")
    (mkApp (mkConst `String.ofList) (mkRawNatLit 0))

#eval main
