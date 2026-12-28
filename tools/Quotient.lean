import Lean.CoreM
open Lean

private def add (env : Kernel.Environment) (d : Declaration) :=
  env.addDeclCore 1000000 1000 d none

private def bindQ (t b : Expr) := mkForall `x .default t b

private def equality (mode : String) : Declaration := Id.run do
  let levels := if mode == "mono" then [] else [`w]
  let u := if mode == "mono" then Level.succ .zero else Level.param `w
  let a := mkSort u
  let output := if mode == "type" then Level.succ .zero else Level.zero
  let family := bindQ a (bindQ (mkBVar 0) (bindQ (mkBVar 1) (mkSort output)))
  if mode == "axiom" then return .axiomDecl ⟨⟨`Eq, [`w], family⟩, false⟩
  let index := if mode == "beta" then
    mkApp (mkLambda `x .default (mkBVar 1) (mkBVar 0)) (mkBVar 0)
    else mkBVar 0
  let target := mkApp3 (mkConst `Eq (levels.map Level.param)) (mkBVar 1) (mkBVar 0) index
  let result := if mode == "extra" then bindQ (mkSort .zero) (target.liftLooseBVars 0 1) else target
  let refl := bindQ a (bindQ (mkBVar 0) result)
  let ctors : List Constructor := match mode with
    | "empty" => []
    | "two" => [⟨`Eq.first, refl⟩, ⟨`Eq.second, refl⟩]
    | _ => [⟨`Eq.otherName, refl⟩]
  return .inductDecl levels 2 [⟨`Eq, family, ctors⟩] false

private def reportQuot (mode : String) (result : Except Kernel.Exception Kernel.Environment) : IO Unit := do
  let detail := match result with
    | .ok _ => "ok"
    | .error (.unknownConstant _ name) => s!"unknownConstant {name}"
    | .error (.alreadyDeclared _ name) => s!"alreadyDeclared {name}"
    | .error (.other _) => "other"
    | .error _ => "unexpected"
  IO.println s!"QUOT {mode} {result.isOk} {detail}"

#eval show IO Unit from do
  let bare := (← mkEmptyEnvironment).toKernelEnv
  for mode in ["missing", "axiom", "empty", "two", "extra", "mono", "type", "beta", "valid"] do
    let .ok env := (if mode == "missing" then .ok bare else add bare (equality mode))
      | throw (IO.userError s!"bad fixture {mode}")
    let result := add env .quotDecl
    reportQuot mode result
    if mode == "valid" then
      let .ok ready := result | throw (IO.userError "missing quotient")
      reportQuot "repeat" (add ready .quotDecl)
      for name in [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound] do
        let .ok occupied := add env (.axiomDecl ⟨⟨name, [], mkSort .zero⟩, false⟩)
          | throw (IO.userError "could not reserve name")
        reportQuot name.toString (add occupied .quotDecl)
