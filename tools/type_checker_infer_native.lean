import Lean

open Lean

@[extern "lean_ruby_type_checker_infer_code"]
opaque nativeInferCode
    (env : @& Kernel.Environment)
    (term : @& Expr)
    (expected : @& Expr) : UInt8

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let kenv := env.toKernelEnv
  let nat := mkConst ``Nat
  let sort0 := mkSort Level.zero
  let invalidApp := mkApp (mkConst ``Nat.succ) (mkConst ``True.intro)
  let badLambda := mkLambda `x .strictImplicit (mkRawNatLit 0) (mkBVar 0)
  let badLambdaType := mkForall `x .strictImplicit (mkRawNatLit 0) (mkRawNatLit 0)
  let badLambdaNameType := mkForall `y .strictImplicit (mkRawNatLit 0) (mkRawNatLit 0)
  let badLambdaInfoType := mkForall `x .default (mkRawNatLit 0) (mkRawNatLit 0)
  let badPi := mkForall `x .default (mkRawNatLit 0) nat
  let badValueLet := mkLet `z nat (mkConst ``True.intro) (mkConst ``Nat.zero) true
  let badTypeLet := mkLet `z (mkConst ``Nat.zero) (mkConst ``Nat.zero) (mkConst ``Nat.zero) true
  let annotated := mkMData {} (mkConst ``Nat.zero)
  let orphanSort := mkSort (.param `unlisted)
  let orphanSortType := mkSort (.succ (.param `unlisted))
  let looseBVar := mkBVar 0
  let looseLambda := mkLambda `x .default (mkBVar 0) (mkBVar 0)
  let looseLet := mkLet `z nat (mkBVar 0) (mkConst ``Nat.zero)
  let dependentLet := mkLet `A (mkSort (.succ Level.zero)) nat
    (mkLambda `arg .implicit (mkBVar 0) (mkBVar 0))
  let dependentLetType := mkLet `A (mkSort (.succ Level.zero)) nat
    (mkForall `arg .implicit (mkBVar 0) (mkBVar 1))
  let cases := #[
    nativeInferCode kenv invalidApp nat,
    nativeInferCode kenv badLambda badLambdaType,
    nativeInferCode kenv badPi sort0,
    nativeInferCode kenv badValueLet nat,
    nativeInferCode kenv badTypeLet nat,
    nativeInferCode kenv annotated nat,
    nativeInferCode kenv orphanSort orphanSortType,
    nativeInferCode kenv looseBVar nat,
    nativeInferCode kenv looseLambda sort0,
    nativeInferCode kenv looseLet nat,
    nativeInferCode kenv dependentLet dependentLetType,
    nativeInferCode kenv badLambda badLambdaNameType,
    nativeInferCode kenv badLambda badLambdaInfoType
  ]
  IO.println (toJson (cases.map UInt8.toNat)).compress
