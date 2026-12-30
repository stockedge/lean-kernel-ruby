import Lean

open Lean

private def report (label : String) (e : Expr) : IO Unit := do
  IO.println s!"EXPRPUBLIC {label} atomic={e.isAtomic} range={e.looseBVarRange} has0={e.hasLooseBVar 0} has1={e.hasLooseBVar 1} have={e.isHave}"

def main : IO Unit := do
  let b0 := Expr.bvar 0
  let b1 := Expr.bvar 1
  let p := Expr.forallE `x (Expr.const `Nat []) (Expr.const `Nat []) BinderInfo.default
  let dependent := Expr.forallE `x (Expr.const `Nat []) b0 BinderInfo.default
  let wrapped := mkApp (Expr.const `outParam []) (mkApp (mkApp (Expr.const `optParam []) (Expr.const `Nat [])) (Expr.bvar 4))
  report "bvar0" b0
  report "bvar1" b1
  report "constant" (Expr.const `Nat [])
  report "app" (Expr.app (Expr.const `f []) b1)
  report "mdata" (Expr.mdata {} b1)
  report "projection" (Expr.proj `Pair 0 b1)
  report "pi-arrow" p
  report "pi-dependent" dependent
  report "pi-loose-outer" (Expr.forallE `x (Expr.const `Nat []) b1 BinderInfo.default)
  report "have" (Expr.letE `x (Expr.const `Nat []) (Expr.lit (.natVal 1)) (Expr.const `Nat []) true)
  report "let" (Expr.letE `x (Expr.const `Nat []) (Expr.lit (.natVal 1)) b0 false)
  IO.println s!"EXPRPUBLIC consume={Expr.consumeTypeAnnotations wrapped == Expr.const `Nat []} nested={Expr.consumeTypeAnnotations (Expr.app (Expr.const `List []) wrapped) == Expr.app (Expr.const `List []) wrapped}"
