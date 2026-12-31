import Lean.Expr
open Lean

private def report (label : String) (a b : Expr) : IO Unit :=
  IO.println s!"EXPREQ {label} {Expr.eqv a b} {Expr.equal a b}"

#eval show IO Unit from do
  let nat := Expr.const `Nat []
  let x := Expr.lam `x nat (.bvar 0) .default
  let y := Expr.lam `y nat (.bvar 0) .default
  let anonymousLam := Expr.lam .anonymous nat (.bvar 0) .default
  let underscoreLam := Expr.lam (.str .anonymous "_") nat (.bvar 0) .default
  let anonymousPi := mkForall .anonymous .default nat nat
  let underscorePi := mkForall (.str .anonymous "_") .default nat nat
  let structuredX := Expr.lam (Name.str (Name.str .anonymous "a") "x") nat (.bvar 0) .default
  let structuredY := Expr.lam (Name.str .anonymous "a.y") nat (.bvar 0) .default
  let piStructuredX := mkForall (Name.str (Name.str .anonymous "a") "x") .default nat nat
  let piStructuredY := mkForall (Name.str .anonymous "a.y") .default nat nat
  let implicitX := Expr.lam `x nat (.bvar 0) .implicit
  report "binder-name" x y
  report "binder-short-name" anonymousLam underscoreLam
  report "pi-short-name" anonymousPi underscorePi
  report "binder-anonymous-canonical" anonymousLam (Expr.lam .anonymous nat (.bvar 0) .default)
  report "pi-anonymous-canonical" anonymousPi (mkForall .anonymous .default nat nat)
  report "binder-structured-name" structuredX structuredY
  report "pi-structured-name" piStructuredX piStructuredY
  report "binder-info" x implicitX
  report "binder-body" x (Expr.lam `x nat (.bvar 1) .default)
  let letX := Expr.letE `x nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letY := Expr.letE `y nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letNondep := Expr.letE `x nat (Expr.lit (.natVal 1)) (.bvar 0) true
  let letNondepY := Expr.letE `y nat (Expr.lit (.natVal 1)) (.bvar 0) true
  let letStructuredX := Expr.letE (Name.str (Name.str .anonymous "a") "x") nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letStructuredY := Expr.letE (Name.str .anonymous "a.y") nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letAnonymous := Expr.letE .anonymous nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letUnderscore := Expr.letE (.str .anonymous "_") nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letXFalse := Expr.letE `x nat (Expr.lit (.natVal 1)) (.bvar 0) false
  let letXFalseAgain := Expr.letE `x nat (Expr.lit (.natVal 1)) (.bvar 0) false
  report "let-name" letX letY
  report "let-name-six-false" letX letY
  report "let-name-six-true" letNondep letNondepY
  report "let-structured-name-false" letStructuredX letStructuredY
  report "let-nondep" letX letNondep
  report "let-body" letX (Expr.letE `x nat (Expr.lit (.natVal 1)) nat false)
  report "let-short-name" letAnonymous letUnderscore
  report "let-default-false" letXFalse letXFalseAgain
  report "let-anonymous-canonical" letAnonymous
    (Expr.letE .anonymous nat (Expr.lit (.natVal 1)) (.bvar 0) false)
  let metadata := ({} : MData).insert `k (.ofNat 1)
  let metadataSame := ({} : MData).insert `k (.ofNat 1)
  let metadataReverse := (({} : MData).insert `b (.ofBool true)).insert `k (.ofNat 1)
  let metadataForward := (({} : MData).insert `k (.ofNat 1)).insert `b (.ofBool true)
  report "mdata-same" (.mdata metadata nat) (.mdata metadataSame nat)
  report "mdata-representation" (.mdata metadata nat) (.mdata metadataSame nat)
  report "mdata-map-order" (.mdata metadataForward nat) (.mdata metadataReverse nat)
  report "mdata-value" (.mdata metadata nat) (.mdata (({} : MData).insert `k (.ofNat 2)) nat)
  report "mdata-body" (.mdata metadata nat) (.mdata metadata (Expr.const `Bool []))
  let proj := Expr.proj `Pair 0 (Expr.const `p [])
  report "projection-sname" proj (Expr.proj `Other 0 (Expr.const `p []))
  report "projection-index" proj (Expr.proj `Pair 1 (Expr.const `p []))
  report "projection-subject" proj (Expr.proj `Pair 0 (Expr.const `q []))
  report "level" (Expr.sort (.param `u)) (Expr.sort (.param `v))
  report "same-level" (Expr.sort (.succ (.param `u))) (Expr.sort (.succ (.param `u)))
  report "const-level" (Expr.const `C [.param `u]) (Expr.const `C [.param `v])
  report "app-assoc" (.app (.app (Expr.const `f []) (Expr.const `a [])) (Expr.const `b [])) (.app (Expr.const `f []) (Expr.const `a []))
