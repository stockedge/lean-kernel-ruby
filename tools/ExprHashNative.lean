import Lean
open Lean

@[extern "lean_ruby_expr_hash"]
opaque nativeExprHash (e : @& Expr) : UInt32
@[extern "lean_ruby_expr_eqv"]
opaque nativeExprEqv (a b : @& Expr) : UInt8
@[extern "lean_ruby_expr_equal"]
opaque nativeExprEqual (a b : @& Expr) : UInt8

private def reportHash (label : String) (e : Expr) : IO Unit := do
  let cpp := nativeExprHash e
  IO.println s!"EXPHASH {label} cpp={cpp.toNat} lean={hash e}"

private def reportEq (label : String) (a b : Expr) : IO Unit := do
  let cppEqv := nativeExprEqv a b == 1
  let cppEqual := nativeExprEqual a b == 1
  IO.println s!"EXPREQ {label} cppEqv={cppEqv} cppEqual={cppEqual} leanEqv={Expr.eqv a b} leanEqual={Expr.equal a b}"

private def withMetadata (value : DataValue) (body : Expr := Expr.sort Level.zero) : Expr :=
  Expr.mdata (MData.empty.insert `key value) body

def main : IO Unit := do
  let nameQuoted := Name.str .anonymous "a.b"
  let nameNested := Name.str (Name.str .anonymous "a") "b"
  let nameNumeric := Name.num nameQuoted 2
  let nameStringNumber := Name.str nameQuoted "2"
  let nameBigNumeric := Name.num .anonymous ((2^100) + 7)
  let names : List (String × Name) := [
    ("name-quoted", nameQuoted), ("name-nested", nameNested),
    ("name-numeric", nameNumeric), ("name-string-number", nameStringNumber),
    ("name-big-numeric", nameBigNumeric), ("name-special-delimiter", Name.str .anonymous "»")
  ]
  for (label, name) in names do
    reportHash label (Expr.const name [])
  reportHash "nat-64" (Expr.lit (.natVal ((2^64) - 1)))
  reportHash "nat-65" (Expr.lit (.natVal ((2^65) + 123)))
  reportHash "nat-multiword" (Expr.lit (.natVal ((2^130) + (2^70) + 123)))
  reportHash "string-unicode" (Expr.lit (.strVal "λ雪🙂"))
  reportHash "metadata-empty" (Expr.mdata MData.empty (Expr.sort Level.zero))
  reportHash "metadata-string" (withMetadata (.ofString "payload"))
  reportHash "metadata-nat" (withMetadata (.ofNat (2^100 + 9)))
  reportHash "projection-name" (Expr.proj nameQuoted 2 (Expr.const `Pair []))

  let base := Expr.sort Level.zero
  reportEq "metadata-different" (withMetadata (.ofString "left") base) (withMetadata (.ofString "right") base)
  reportEq "metadata-same" (withMetadata (.ofName nameNumeric) base) (withMetadata (.ofName nameNumeric) base)
  reportEq "metadata-name-different" (withMetadata (.ofName nameNumeric) base) (withMetadata (.ofName nameStringNumber) base)
  reportEq "metadata-syntax-source-info" (withMetadata (.ofSyntax (.atom .none "x")) base)
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨3⟩ true) "x")) base)
  reportEq "binder-name" (Expr.lam `x base (Expr.bvar 0) .default) (Expr.lam `y base (Expr.bvar 0) .default)
  reportEq "binder-info" (Expr.forallE `x base base .default) (Expr.forallE `x base base .implicit)
  reportEq "let-nondep" (Expr.letE `x base base (Expr.bvar 0) false) (Expr.letE `x base base (Expr.bvar 0) true)
  reportEq "quoted-vs-hierarchical" (Expr.const nameQuoted []) (Expr.const nameNested [])
  reportEq "numeric-vs-string-component" (Expr.const nameNumeric []) (Expr.const nameStringNumber [])
  reportEq "large-nat-equal" (Expr.lit (.natVal ((2^130) + (2^70) + 123))) (Expr.lit (.natVal ((2^130) + (2^70) + 123)))
  reportEq "large-nat-different" (Expr.lit (.natVal ((2^130) + (2^70) + 123))) (Expr.lit (.natVal ((2^130) + (2^70) + 124)))
  reportEq "unicode-string-equal" (Expr.lit (.strVal "λ雪🙂")) (Expr.lit (.strVal "λ雪🙂"))
  reportEq "unicode-string-different" (Expr.lit (.strVal "λ雪🙂")) (Expr.lit (.strVal "λ雪😃"))
