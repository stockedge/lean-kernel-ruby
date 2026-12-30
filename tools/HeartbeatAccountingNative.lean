import Lean
open Lean

@[extern "lean_ruby_measure_expr_equal_budgeted"]
opaque measureBudgeted (left right : @& Expr) (budget : USize) : UInt64

@[extern "lean_ruby_measure_expr_equal"]
opaque measureOrdinary (left right : @& Expr) : UInt64

@[extern "lean_ruby_infer_with_limits"]
opaque inferWithLimits (env : @& Kernel.Environment) (term : @& Expr) (maxHeartbeats : USize)
  (cancelTk? : @& Option IO.CancelToken) : UInt64

@[extern "lean_ruby_infer_cumulative_pair"]
opaque inferCumulativePair (env : @& Kernel.Environment) (first second : @& Expr) (maxHeartbeats : USize) : UInt64

@[extern "lean_ruby_infer_cancel_after_limit"]
opaque inferCancelAfterLimit (env : @& Kernel.Environment) (first second : @& Expr) (maxHeartbeats : USize)
  (cancelTk : @& IO.CancelToken) : UInt64

private def lam (name : Name) : Expr :=
  Expr.lam name (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default

private def emit (label : String) (packed : UInt64) : IO Unit := do
  IO.println s!"HB_NATIVE {label} {packed.toNat}"

private def emitSystem (label : String) (packed : UInt64) : IO Unit := do
  IO.println s!"SYS_NATIVE {label} {(packed &&& 255).toNat} {(packed >>> 8).toNat}"

private def emitCumulative (packed : UInt64) : IO Unit := do
  let firstStatus := (packed &&& 255).toNat
  let firstDelta := ((packed >>> 8) &&& 255).toNat
  let secondStatus := ((packed >>> 16) &&& 255).toNat
  let secondDelta := ((packed >>> 24) &&& 255).toNat
  IO.println s!"SYS_NATIVE cumulative-first {firstStatus} {firstDelta}"
  IO.println s!"SYS_NATIVE cumulative-second {secondStatus} {secondDelta}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let kenv := env.toKernelEnv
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

  let loose := mkBVar 0
  let valid := mkConst ``Nat
  let validSort := mkSort Level.zero
  let cancelled ← IO.CancelToken.new
  cancelled.set
  IO.setNumHeartbeats 0
  emitSystem "loose" (inferWithLimits kenv loose 1 none)
  IO.setNumHeartbeats 0
  emitSystem "loose-cancelled" (inferWithLimits kenv loose 1 (some cancelled))
  IO.setNumHeartbeats 0
  emitSystem "valid-cancelled" (inferWithLimits kenv valid 1 (some cancelled))
  IO.setNumHeartbeats 0
  emitSystem "valid-heartbeat" (inferWithLimits kenv valid 1 none)
  IO.setNumHeartbeats 0
  emitSystem "valid-sort" (inferWithLimits kenv validSort 1 none)
  emitCumulative (inferCumulativePair kenv valid (mkConst ``Bool) 1)
  IO.setNumHeartbeats 0
  emitSystem "cancel-at-limit" (inferCancelAfterLimit kenv valid (mkConst ``Bool) 1 cancelled)
