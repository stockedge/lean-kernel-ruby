import Lean.CoreM

open Lean

-- エラボレータの補正を避け、宣言を直接カーネルに渡す。
private def bindParam (domain body : Expr) : Expr :=
  mkForall `x .default domain body

private def identityApp (type value : Expr) : Expr :=
  mkApp (mkLambda `z .default type (mkBVar 0)) value

private def probe (wrapDomain wrapArgument : Bool) : CoreM Unit := do
  let u := mkSort (.succ .zero)
  let a := mkBVar 0
  let family := bindParam u (bindParam a u)
  let domain := if wrapDomain then identityApp u a else a
  let x := if wrapArgument then identityApp (mkBVar 1) (mkBVar 0) else mkBVar 0
  let result := mkApp2 (mkConst `ProbeFamily) (mkBVar 1) x
  let ctor := Constructor.mk `ProbeFamily.mk (bindParam u (bindParam domain result))
  let decl := Declaration.inductDecl [] 2 [⟨`ProbeFamily, family, [ctor]⟩] false
  let outcome := (← getEnv).addDeclCore 1000000 1000 decl none
  IO.println s!"PARAM {wrapDomain} {wrapArgument} {outcome.isOk}"

#eval probe false false
#eval probe true false
#eval probe false true
#eval probe true true

-- 同じ二つの型パラメータを取る相互帰納型。第二の型では別表記を使う。
private def mutualProbe (different : Bool) : CoreM Unit := do
  let u := mkSort (.succ .zero)
  let first := bindParam u (bindParam (mkBVar 0) u)
  let secondDomain := if different then mkConst `Nat else identityApp u (mkBVar 0)
  let second := bindParam u (bindParam secondDomain u)
  let families := [InductiveType.mk `ProbeLeft first [], InductiveType.mk `ProbeRight second []]
  let decl := Declaration.inductDecl [] 2 families false
  let outcome := (← getEnv).addDeclCore 1000000 1000 decl none
  IO.println s!"PARAM mutual {different} {outcome.isOk}"

#eval mutualProbe false
#eval mutualProbe true
