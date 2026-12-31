import Lean
import tools.KernelReductionFixture

open Lean

@[extern "lean_ruby_reduction_whnf_core"]
opaque nativeWhnfCore (env : @& Kernel.Environment) (term expected : @& Expr)
    (cheapRec cheapProj : UInt8) : UInt8

@[extern "lean_ruby_reduction_unfold"]
opaque nativeUnfold (env : @& Kernel.Environment) (term expected : @& Expr)
    (expectedSome : UInt8) : UInt8

@[extern "lean_ruby_defeq"]
opaque nativeDefEq (env : @& Kernel.Environment) (left right : @& Expr) : UInt8

private def coreRow (env : Kernel.Environment) (label : String) (term expected : Expr)
    (cheapRec cheapProj : Bool := false) : IO Unit :=
  IO.println s!"REDAPI core-{label} {nativeWhnfCore env term expected (if cheapRec then 1 else 0) (if cheapProj then 1 else 0)}"

private def unfoldRow (env : Kernel.Environment) (label : String) (term expected : Expr)
    (expectedSome : Bool) : IO Unit :=
  IO.println s!"REDAPI unfold-{label} {nativeUnfold env term expected (if expectedSome then 1 else 0)}"

private def defeqRow (env : Kernel.Environment) (label : String) (left right : Expr) : IO Unit :=
    IO.println s!"DEFEQAPI {label} {nativeDefEq env left right}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }, { module := `tools.KernelReductionFixture }] {}
  let kenv := env.toKernelEnv
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let one := mkRawNatLit 1
  let boxValue := (env.find? ``apiBoxAlias).get!.value?.get!
  let five := boxValue.getAppArgs.back!
  let alias := mkConst ``apiNatAlias
  let id := mkConst ``apiIdNat
  let idBody := mkLambda `x .default nat (mkBVar 0)
  let idCall := mkApp id five
  coreRow kenv "alias-stuck" alias alias
  coreRow kenv "id-call-stuck" idCall idCall

  let bit := mkConst ``ApiBit
  let motive := mkLambda `b .default bit nat
  let recCall := mkAppN (mkConst ``ApiBit.rec [Level.one]) #[motive, zero, one, mkConst ``apiOnAlias]
  coreRow kenv "rec-normal" recCall one
  coreRow kenv "rec-cheap-rec" recCall recCall true false
  coreRow kenv "rec-cheap-proj" recCall one false true
  coreRow kenv "rec-both-cheap" recCall recCall true true

  let projection := mkProj ``ApiBox 0 (mkConst ``apiBoxAlias)
  let literalProjection := mkProj ``ApiBox 0 (mkApp (mkConst ``ApiBox.mk) five)
  coreRow kenv "proj-literal-field" literalProjection five
  coreRow kenv "proj-normal" projection five
  coreRow kenv "proj-cheap-rec" projection five true false
  coreRow kenv "proj-cheap-proj" projection projection false true
  coreRow kenv "proj-both-cheap" projection projection true true

  let projection2 := mkProj ``ApiBox 0 (mkConst ``apiBoxAlias2)
  let pairProjection := mkProj ``ApiPair 0 (mkConst ``apiPairAlias)
  let pairRightProjection := mkProj ``ApiPair 1 (mkConst ``apiPairAlias)
  defeqRow kenv "projection-alias-field" projection five
  defeqRow kenv "projection-alias-constructor" projection literalProjection
  defeqRow kenv "projection-two-aliases" projection projection2
  defeqRow kenv "projection-alias-wrong-field" projection (mkApp (mkConst ``Nat.succ) five)
  defeqRow kenv "projection-pair-first" pairProjection zero
  defeqRow kenv "projection-pair-second" pairRightProjection one
  defeqRow kenv "projection-pair-distinct" pairProjection pairRightProjection

  unfoldRow kenv "definition" alias (mkConst ``Nat.zero) true
  unfoldRow kenv "application" idCall (mkApp idBody five) true
  unfoldRow kenv "no-value" (mkConst ``Nat) zero false
  unfoldRow kenv "unknown" (mkConst `notImported) zero false
  unfoldRow kenv "missing-level" (mkConst ``apiUniverseSort) zero false
  unfoldRow kenv "one-level" (mkConst ``apiUniverseSort [Level.zero]) (mkSort Level.zero) true
