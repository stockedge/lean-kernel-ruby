import Lean
open Lean

@[extern "lean_ruby_measure_expr_equal_budgeted"]
opaque measureBudgeted (left right : @& Expr) (budget : USize) : UInt64

@[extern "lean_ruby_measure_expr_equal"]
opaque measureOrdinary (left right : @& Expr) : UInt64

private def lam (name : Name) : Expr :=
  Expr.lam name (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default

private def emit (label : String) (packed : UInt64) : IO Unit := do
  IO.println s!"HB_NATIVE {label} {packed.toNat}"

def main : IO Unit := do
  let left := lam `x
  let right := lam `y
  let nestedLeft := Expr.app (Expr.const `f []) left
  let nestedRight := Expr.app (Expr.const `f []) right
  let mismatchA := Expr.app (Expr.const `f []) (Expr.const `A [])
  let mismatchB := Expr.app (Expr.const `f []) (Expr.const `B [])
  emit "binder-budget-1" (measureBudgeted left right 1)
  emit "binder-budget-0" (measureBudgeted left right 0)
  emit "nested-budget-1" (measureBudgeted nestedLeft nestedRight 1)
  emit "hash-budget-0" (measureBudgeted mismatchA mismatchB 0)
  emit "ordinary-binder" (measureOrdinary left right)
  emit "ordinary-nested" (measureOrdinary nestedLeft nestedRight)
  emit "ordinary-hash" (measureOrdinary mismatchA mismatchB)
