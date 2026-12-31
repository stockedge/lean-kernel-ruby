import Lean
open Lean

private def emit (label : String) (actual expected : Expr) : IO Unit :=
  IO.println s!"BINDX {label} {actual == expected}"

unsafe def main : IO Unit := do
  let nat := mkConst ``Nat
  let f := mkConst `f
  let a := mkConst `A
  let b := mkConst `B
  let anonymous := Name.anonymous
  let underscore := Name.str .anonymous "_"
  let structured := Name.str (Name.str .anonymous "outer") "inner"

  let liftedInput := Expr.lam anonymous nat
    (Expr.forallE structured nat (mkAppN f #[mkBVar 2, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  let liftedExpected := Expr.lam anonymous nat
    (Expr.forallE structured nat (mkAppN f #[mkBVar 3, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  emit "lift-keeps-binder-metadata" (liftedInput.liftLooseBVars 0 1) liftedExpected

  let instInput := Expr.lam anonymous nat
    (Expr.forallE structured nat (mkAppN f #[mkBVar 3, mkBVar 2, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  let instExpected := Expr.lam anonymous nat
    (Expr.forallE structured nat (mkAppN f #[b, a, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  emit "instantiate-keeps-binder-metadata" (instInput.instantiate #[a, b]) instExpected
  let revExpected := Expr.lam anonymous nat
    (Expr.forallE structured nat (mkAppN f #[a, b, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  emit "instantiate-rev-keeps-binder-metadata" (instInput.instantiateRev #[a, b]) revExpected

  let x := mkFVar { name := `abstracted }
  let abstractInput := Expr.lam anonymous nat
    (Expr.forallE underscore nat (mkAppN f #[x, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  let abstractExpected := Expr.lam anonymous nat
    (Expr.forallE underscore nat (mkAppN f #[mkBVar 2, mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  emit "abstract-keeps-binder-metadata" (abstractInput.abstract #[x]) abstractExpected

  let betaFn := Expr.lam anonymous nat
    (Expr.lam structured nat (mkAppN f #[mkBVar 1, mkBVar 0]) BinderInfo.strictImplicit)
    BinderInfo.implicit
  let betaExpected := Expr.lam structured nat (mkAppN f #[a, mkBVar 0]) BinderInfo.strictImplicit
  emit "beta-keeps-inner-binder-metadata" (betaFn.beta #[a]) betaExpected

  let letInput := Expr.letE anonymous nat (mkRawNatLit 0) (mkAppN f #[mkBVar 2, mkBVar 0]) true
  let letExpected := Expr.letE anonymous nat (mkRawNatLit 0) (mkAppN f #[mkBVar 3, mkBVar 0]) true
  emit "shift-keeps-nondep-let-metadata" (letInput.liftLooseBVars 0 1) letExpected

  let levelInput := Expr.lam structured (mkSort (.param `u)) (mkBVar 0) BinderInfo.implicit
  let levelExpected := Expr.lam structured (mkSort .zero) (mkBVar 0) BinderInfo.implicit
  emit "level-substitution-keeps-binder-metadata"
    (levelInput.instantiateLevelParams [`u] [.zero]) levelExpected
