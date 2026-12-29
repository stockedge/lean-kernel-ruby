import Lean.CoreM
open Lean

-- 式の型検査は行わず、商型の簡約を有効にする条件だけを観察する。
#eval show CoreM Unit from do
  let n := mkConst `Nat
  let z := mkRawNatLit 0
  let x := mkRawNatLit 7
  let f := mkLambda `x .default n (mkBVar 0)
  let q := mkApp3 (mkConst `Quot.mk [.one]) n z x
  let term := mkApp5 (mkConst `Quot.ind [.one]) n z n f q
  for imports in [#[], #[{module := `EmptyImport : Import}]] do
    let env ← importModules imports {} (level := .exported)
    let value ← ofExceptKernelException (Kernel.whnf env {} term)
    IO.println s!"IMPORTQUOT {imports.size} {env.toKernelEnv.quotInit} {env.contains `Quot} {value == x}"

#eval show CoreM Unit from do
  for all in [false, true] do
    let env ← importModules #[{module := `Init.Prelude, isExported := true, importAll := all}]
      {} (level := .exported)
    let term := mkConst `Lean.firstFrontendMacroScope
    let value ← ofExceptKernelException (Kernel.whnf env {} term)
    let same ← ofExceptKernelException (Kernel.isDefEq env {} term (mkRawNatLit Lean.firstFrontendMacroScope))
    IO.println s!"IMPORTREDUCE {all} {value == term} {same} {Lean.firstFrontendMacroScope}"
