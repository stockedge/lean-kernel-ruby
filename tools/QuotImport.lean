import Lean.CoreM
open Lean

-- 型検査を通らない項でも、whnf の計算規則を単独で観察できる。
private def probe : Expr :=
  let z := mkRawNatLit 0
  let mk := mkApp3 (mkConst `Quot.mk) z z (mkRawNatLit 7)
  let id := mkLambda `x .default (mkSort .zero) (mkBVar 0)
  mkApp6 (mkConst `Quot.lift) z z z id z mk

def main : IO Unit := do
  initSearchPath (← findSysroot)
  for imports in [#[], #[({module := `Bare} : Import)]] do
    let env ← importModules imports {}
    let k := env.toKernelEnv
    let reduced := match Kernel.whnf env {} probe with
      | .ok e => if e == mkRawNatLit 7 then "seven" else if e == probe then "stuck" else "other"
      | .error _ => "error"
    let added := match k.addDeclCore 0 0 .quotDecl none with
      | .ok next => if (next.find? `Quot).isSome then "declared" else "unchanged"
      | .error (.unknownConstant _ n) => n.toString
      | .error _ => "other"
    IO.println (Json.arr #[toJson k.quotInit, toJson (k.find? `Quot).isSome,
      toJson added, toJson reduced, toJson (Kernel.check env {} probe).isOk]).compress
