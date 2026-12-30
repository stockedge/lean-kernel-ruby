import Lean
open Lean

def emit (label : String) (a b : Expr) (budget : USize) : IO Unit := do
  IO.println s!"EXPREQ_BUDGET {label} {← Expr.eqvBudgeted a b budget}"

def emitStrict (label : String) (a b : Expr) (budget : USize) : IO Unit := do
  IO.println s!"EXPREQ_BUDGET {label} {← Expr.equalBudgeted a b budget}"

def lam (name : String) : Expr :=
  Expr.lam (Name.mkSimple name) (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default

def shared (name : String) : Expr := Id.run do
  let child := lam name
  return Expr.app (Expr.app (Expr.const `f []) child) child

def unshared (leftName rightName : String) : Expr :=
  Expr.app (Expr.app (Expr.const `f []) (lam leftName)) (lam rightName)

def main : IO Unit := do
  let leftString := String.ofList ['é']
  let rightString := String.ofList ['é']
  let sharedLeft := shared "x"
  let sharedRight := shared "p"
  let unsharedLeft := unshared "x" "y"
  let unsharedRight := unshared "p" "q"
  emit "shared-3" sharedLeft sharedRight 3
  emit "unshared-3" unsharedLeft unsharedRight 3
  emit "unshared-4" unsharedLeft unsharedRight 4
  emitStrict "binder-name-0"
    (Expr.lam `x (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default)
    (Expr.lam `y (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) 0
  emitStrict "binder-name-1"
    (Expr.lam `x (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default)
    (Expr.lam `y (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) 1
  emitStrict "string-literal-1"
    (Expr.lit (Literal.strVal leftString))
    (Expr.lit (Literal.strVal rightString)) 1
  emitStrict "string-literal-2"
    (Expr.lit (Literal.strVal leftString))
    (Expr.lit (Literal.strVal rightString)) 2
  emitStrict "string-literal-different-0"
    (Expr.lit (Literal.strVal leftString))
    (Expr.lit (Literal.strVal (String.ofList ['ø']))) 0
  emit "nested-hash-mismatch-0"
    (Expr.app (Expr.const `f []) (Expr.const `A []))
    (Expr.app (Expr.const `f []) (Expr.const `B [])) 0
  emit "universe-hash-mismatch-0"
    (Expr.const `C [Level.param `u])
    (Expr.const `C [Level.param `v]) 0
