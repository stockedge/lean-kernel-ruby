import Lean.CoreM
open Lean

#eval show CoreM Unit from do
  for all in [false, true] do
    let env ← importModules #[{module := `Init.Prelude, isExported := true, importAll := all}]
      {} (level := .exported)
    let term := mkConst `Lean.firstFrontendMacroScope
    let value ← ofExceptKernelException (Kernel.whnf env {} term)
    let same ← ofExceptKernelException (Kernel.isDefEq env {} term (mkRawNatLit Lean.firstFrontendMacroScope))
    IO.println s!"IMPORTREDUCE {all} {value == term} {same} {Lean.firstFrontendMacroScope}"
