import Lean.CoreM
open Lean

private def category : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant"
  | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other .. => "other"
  | _ => "unexpected"

private def diagnose (label : String) (decl : Declaration) : CoreM Unit := do
  let result := (← getEnv).addDeclCore 1000000 1000 decl none
  let kind := match result with
    | .ok _ => "ok"
    | .error e => category e
  IO.println s!"DIAG {label} {kind}"

#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let z := mkRawNatLit 0
  let f := mkFVar ⟨`f⟩
  let m := mkMVar ⟨`m⟩
  let decl := fun (t v : Expr) ↦ Declaration.defnDecl {
    name := `Probe, levelParams := [], type := t, value := v, hints := .opaque, safety := .safe }
  diagnose "valid" (decl n z)
  diagnose "unknown" (decl n (mkConst `Absent))
  diagnose "duplicate" (.axiomDecl {name := ``Nat, levelParams := [], type := n, isUnsafe := false})
  diagnose "mismatch" (decl n n)
  diagnose "meta" (decl n m)
  diagnose "free" (decl n f)
  diagnose "both" (decl n (mkApp f m))
  diagnose "badHead" (decl n (mkApp z z))
  diagnose "badType" (decl z z)
  diagnose "badLet" (decl n (mkLet `x n n z))
  diagnose "badArg" (decl n (mkApp (mkConst ``Nat.succ) n))
  diagnose "badProj" (decl n (mkProj ``Nat 0 z))
  diagnose "loose" (decl n (mkBVar 0))
  diagnose "theorem" (.thmDecl {name := `Probe, levelParams := [], type := n, value := z})
  let u := Level.param `u
  let all := fun (body : Expr) ↦ mkForall `α .default (mkSort u)
    (mkForall `x .default (mkBVar 0) body)
  let statement := all (mkApp3 (mkConst ``Eq [u]) (mkBVar 1) (mkBVar 0) (mkBVar 0))
  let proof := mkLambda `α .default (mkSort u) (mkLambda `x .default (mkBVar 0)
    (mkApp2 (mkConst ``Eq.refl [u]) (mkBVar 1) (mkBVar 0)))
  let thm := fun (t v : Expr) ↦ Declaration.thmDecl {
    name := `Probe, levelParams := [`u], type := t, value := v }
  diagnose "polyRefl" (thm statement proof)
  diagnose "polyMismatch" (thm statement z)
  diagnose "polyNotProp" (thm (mkSort u) proof)
  diagnose "arity" (decl n (mkConst ``Nat [.one]))
  diagnose "missingRecLevel" (decl n (mkConst ``Nat.rec))
  diagnose "universe" (decl (mkSort (.param `u)) n)
