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
    | .error (.other msg) => s!"other {msg}"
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
      let token ← IO.CancelToken.new
      token.set
      let ax := Declaration.axiomDecl ⟨⟨`AfterQuot, [], mkSort .zero⟩, false⟩
      for (label, cancel) in [("budget", none), ("cancel", some token)] do
        let result := (Task.spawn (prio := .dedicated) fun _ =>
          match env.addDeclCore 1 1 .quotDecl cancel with
          | .ok child => s!"ok {(child.addDeclCore 1 1 ax none).isOk}"
          | .error .deterministicTimeout => "timeout"
          | .error .interrupted => "interrupt"
          | .error _ => "other").get
        IO.println s!"QLIMIT {label} {result}"
      let .ok ready := result | throw (IO.userError "missing quotient")
      -- 空の環境から始めたので、ここにある定数はすべて今回追加したもの。
      for (label, branch) in [("parent", env), ("child", ready)] do
        let names := branch.constants.foldStage2 (fun acc name _ => acc.push name.toString) #[]
        IO.println s!"QENV {label} {branch.quotInit} {(toJson names).compress}"
      reportQuot "repeat" (add ready .quotDecl)
      for name in [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound] do
        let .ok occupied := add env (.axiomDecl ⟨⟨name, [], mkSort .zero⟩, false⟩)
          | throw (IO.userError "could not reserve name")
        reportQuot name.toString (add occupied .quotDecl)

-- 型検査を介さず、弱頭簡約が参照する引数だけを変える。
#eval show CoreM Unit from do
  let ready ← getEnv
  let bare ← mkEmptyEnvironment
  let n := mkConst ``Nat
  let z := mkRawNatLit 0
  let x := mkRawNatLit 7
  let f := mkLambda `x .default n (mkBVar 0)
  let mk := mkApp2 (mkConst ``Quot.mk [.one]) n z
  let q := mkApp mk x
  for (name, levels, args) in [(``Quot.lift, [Level.one, .one], #[n,z,n,f,z]),
      (``Quot.ind, [.one], #[n,z,n,f])] do
    let base := mkAppN (mkConst name levels) args
    for (label, term) in [("normal", mkApp base q), ("partial", base),
        ("shortMk", mkApp base mk), ("longMk", mkApp base (mkApp q z)),
        ("extra", mkApp2 base q z), ("levels", mkApp (mkAppN (mkConst name) args) q),
        ("let", mkApp base (mkLet `q n q (mkBVar 0)))] do
      for (flag, env) in [(true, ready), (false, bare)] do
        let answer := match Kernel.whnf env {} term with
          | .ok v => if v == term then "stuck" else if v == x then "seven"
                     else if v == mkApp x z then "applied" else "unexpected"
          | .error _ => "error"
        IO.println s!"QRED {name} {label} {flag} {answer}"
