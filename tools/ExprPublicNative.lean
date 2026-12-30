import Lean

open Lean

@[extern "lean_ruby_kernel_expr_is_arrow"]
opaque kernelExprIsArrow (e : @& Expr) : UInt8

@[extern "lean_ruby_kernel_expr_consume_type_annotations"]
opaque kernelExprConsumeTypeAnnotations (e : @& Expr) : Expr

private def reportArrow (label : String) (e : Expr) : IO Unit :=
  IO.println s!"EXPRNATIVE arrow-{label} {kernelExprIsArrow e == 1}"

def main : IO Unit := do
  let nat := Expr.const `Nat []
  let b0 := Expr.bvar 0
  let b1 := Expr.bvar 1
  reportArrow "plain" (Expr.forallE `x nat nat BinderInfo.default)
  reportArrow "dependent" (Expr.forallE `x nat b0 BinderInfo.default)
  reportArrow "outer-bvar" (Expr.forallE `x nat b1 BinderInfo.default)
  reportArrow "non-pi" (Expr.lam `x nat b0 BinderInfo.default)

  let out := mkApp (Expr.const `outParam []) nat
  let semi := mkApp (Expr.const `semiOutParam []) nat
  let opt := mkApp2 (Expr.const `optParam []) nat (Expr.lit (.natVal 3))
  let auto := mkApp2 (Expr.const `autoParam []) nat (Expr.lit (.natVal 3))
  let nested := mkApp (Expr.const `outParam []) opt
  let hidden := mkApp (Expr.const `List []) out
  let unknown := Expr.const `unknownAnnotation []
  for (label, input, expected) in [
      ("out", out, nat), ("semi", semi, nat), ("opt", opt, nat), ("auto", auto, nat),
      ("nested", nested, nat), ("inner", hidden, hidden), ("unrecognized", unknown, unknown)] do
    let output := kernelExprConsumeTypeAnnotations input
    IO.println s!"EXPRNATIVE consume-{label} {Expr.equal output expected}"
