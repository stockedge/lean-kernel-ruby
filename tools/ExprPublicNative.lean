import Lean

open Lean

@[extern "lean_ruby_kernel_expr_is_arrow"]
opaque kernelExprIsArrow (e : @& Expr) : UInt8
@[extern "lean_ruby_kernel_expr_cache_signature"]
opaque kernelExprCacheSignature (e : @& Expr) : UInt64

@[extern "lean_ruby_kernel_expr_consume_type_annotations"]
opaque kernelExprConsumeTypeAnnotations (e : @& Expr) : Expr

private def reportArrow (label : String) (e : Expr) : IO Unit :=
  IO.println s!"EXPRNATIVE arrow-{label} {kernelExprIsArrow e == 1}"

private def reportCache (label : String) (e : Expr) : IO Unit := do
  let cpp := kernelExprCacheSignature e
  let data := e.data
  let lean := (if data.hasExprMVar then 1 else 0) +
    (if data.hasLevelMVar then 2 else 0) + (if data.hasFVar then 4 else 0) +
    (if data.hasLevelParam then 8 else 0) + data.looseBVarRange.toUInt64 * 256
  IO.println s!"EXPRCACHE {label} cpp={cpp.toNat} lean={lean.toNat}"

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

  let em := Expr.mvar ⟨`m⟩
  let fm := Expr.fvar ⟨`f⟩
  let lm := Level.mvar ⟨`u⟩
  let lp := Level.param `v
  let constLevel := Expr.const `C [Level.max lp (Level.succ lm)]
  let levelSort := Expr.sort (Level.imax lm (Level.succ lp))
  let mixed := Expr.app (Expr.app (Expr.const `f []) fm) (Expr.app em (Expr.bvar 3))
  let cases : List (String × Expr) := [
    ("bvar", Expr.bvar 2),
    ("fvar", fm),
    ("expr-mvar", em),
    ("sort-zero", Expr.sort Level.zero),
    ("sort-univ-mvar", levelSort),
    ("const", Expr.const `Nat []),
    ("const-univ-param", Expr.const `Poly [lp]),
    ("app-mixed", mixed),
    ("lambda", Expr.lam `x (Expr.const `Nat []) (Expr.bvar 0) BinderInfo.default),
    ("forall-mixed", Expr.forallE `x constLevel (Expr.app (Expr.bvar 0) (Expr.fvar ⟨`g⟩)) BinderInfo.default),
    ("let-mixed", Expr.letE `x (Expr.sort lm) fm (Expr.app em (Expr.bvar 4)) false),
    ("nat-literal", Expr.lit (.natVal 4)),
    ("string-literal", Expr.lit (.strVal "s")),
    ("mdata-mixed", Expr.mdata {} (Expr.app fm (Expr.sort lp))),
    ("projection-mixed", Expr.proj `Pair 0 (Expr.app em (Expr.bvar 5)))
  ]
  for (label, e) in cases do
    reportCache label e
