import Lean.CoreM
open Lean

private def add (env : Environment) (decl : Declaration) :=
  env.addDeclCore 0 10000 decl none

private def ax (name : Name) (type : Expr) : Declaration :=
  .axiomDecl ⟨⟨name, [], type⟩, false⟩

private def defn (name : Name) (type value : Expr) (hints : ReducibilityHints) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }

private def report (env : Environment) (label : String) (a b : Expr) : CoreM Unit := do
  let answer ← ofExceptKernelException (Kernel.isDefEq env {} a b)
  IO.println s!"DETAETA {label} {answer}"

#eval show CoreM Unit from do
  let base ← getEnv
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let succZero := mkApp (mkConst ``Nat.succ) zero
  let fnTy := mkForall `x .default nat nat
  let .ok env := add base (defn `EtaFnType (mkSort .one) fnTy (.regular 0))
    | throwError "EtaFnType"
  let .ok env := add env (ax `etaFn (mkConst `EtaFnType)) | throwError "etaFn"
  let eta := mkLambda `x .default nat (mkApp (mkConst `etaFn) (mkBVar 0))
  report env "eta-type-alias" (mkConst `etaFn) eta
  report env "eta-type-alias-reverse" eta (mkConst `etaFn)
  report env "eta-bad-body" (mkConst `etaFn) (mkLambda `x .default nat zero)
  let .ok env := add env (defn `deltaLow nat zero (.regular 0)) | throwError "deltaLow"
  let .ok env := add env (defn `deltaHigh nat succZero (.regular 1)) | throwError "deltaHigh"
  report env "delta-height-forward" (mkConst `deltaLow) (mkConst `deltaHigh)
  report env "delta-height-reverse" (mkConst `deltaHigh) (mkConst `deltaLow)
  let .ok env := add env (defn `deltaSameHigh nat zero (.regular 1)) | throwError "deltaSameHigh"
  report env "delta-same-value-height" (mkConst `deltaLow) (mkConst `deltaSameHigh)
  let .ok env := add env (defn `deltaAbbrev nat zero .abbrev) | throwError "deltaAbbrev"
  report env "delta-abbrev" (mkConst `deltaAbbrev) zero
  let .ok env := add env (defn `deltaOpaque nat zero .opaque) | throwError "deltaOpaque"
  report env "delta-opaque" (mkConst `deltaOpaque) zero
  let polyTy := mkSort (Level.succ (Level.param `u))
  let polyVal := mkSort (Level.param `u)
  let .ok env := add env (.defnDecl {
    name := `deltaUniverse, levelParams := [`u], type := polyTy, value := polyVal,
    hints := .regular 0, safety := .safe }) | throwError "deltaUniverse"
  report env "delta-universe-zero" (mkConst `deltaUniverse [.zero]) (mkSort .zero)
  report env "delta-universe-one" (mkConst `deltaUniverse [.succ .zero]) (mkSort .one)
