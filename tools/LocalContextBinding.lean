import Lean
open Lean

private def emit (label : String) (actual expected : Expr) : IO Unit :=
  IO.println s!"LCBIND {label} {actual == expected}"

#eval show CoreM Unit from do
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let deadId : FVarId := ⟨`dead⟩
  let dead := mkFVar deadId
  let body := mkConst ``Nat.zero
  let deadCtx := ({} : LocalContext).mkLetDecl deadId `dead nat zero false
  emit "lambda-remove-dead" (deadCtx.mkLambda #[dead] body true) body
  emit "lambda-keep-dead" (deadCtx.mkLambda #[dead] body false)
    (Expr.letE `dead nat zero body false)
  emit "forall-remove-dead" (deadCtx.mkForall #[dead] body true) body
  emit "forall-keep-dead" (deadCtx.mkForall #[dead] body false)
    (Expr.letE `dead nat zero body false)
  let used := deadCtx.mkLambda #[dead] dead true
  emit "used-let-kept" used (Expr.letE `dead nat zero (mkBVar 0) false)

  let nondepCtx := ({} : LocalContext).mkLetDecl deadId `dead nat zero true
  emit "nondep-generalized-lambda" (nondepCtx.mkLambda #[dead] body true true)
    (Expr.lam `dead nat body BinderInfo.default)
  emit "nondep-generalized-forall" (nondepCtx.mkForall #[dead] body true true)
    (Expr.forallE `dead nat body BinderInfo.default)

  let typeId : FVarId := ⟨`T⟩
  let valueId : FVarId := ⟨`x⟩
  let typeVar := mkFVar typeId
  let valueVar := mkFVar valueId
  let dependentCtx := ({} : LocalContext).mkLocalDecl typeId `T (mkSort Level.one)
    |>.mkLocalDecl valueId `x typeVar
  let dependentExpected := Expr.lam `T (mkSort Level.one)
    (Expr.lam `x (mkBVar 0) (mkBVar 0) BinderInfo.default) BinderInfo.default
  emit "dependent-binder-types" (dependentCtx.mkLambda #[typeVar, valueVar] valueVar)
    dependentExpected

  let letId : FVarId := ⟨`y⟩
  let letVar := mkFVar letId
  let nestedCtx := dependentCtx.mkLetDecl letId `y nat zero false
  let nestedExpected := Expr.lam `T (mkSort Level.one) (mkBVar 0) BinderInfo.default
  emit "dead-let-under-dependent-binder" (nestedCtx.mkLambda #[typeVar, letVar] typeVar true)
    nestedExpected

  let anonymousId : FVarId := ⟨`anonymousBinder⟩
  let anonymousVar := mkFVar anonymousId
  let anonymousName := Name.anonymous
  let anonymousCtx := ({} : LocalContext).mkLocalDecl anonymousId anonymousName nat BinderInfo.implicit
  emit "anonymous-implicit-binder" (anonymousCtx.mkLambda #[anonymousVar] anonymousVar)
    (Expr.lam anonymousName nat (mkBVar 0) BinderInfo.implicit)

  let underscoreId : FVarId := ⟨`underscoreBinder⟩
  let underscoreVar := mkFVar underscoreId
  let underscoreName := Name.str .anonymous "_"
  let underscoreCtx := ({} : LocalContext).mkLocalDecl underscoreId underscoreName nat BinderInfo.implicit
  emit "literal-underscore-implicit-binder" (underscoreCtx.mkLambda #[underscoreVar] underscoreVar)
    (Expr.lam underscoreName nat (mkBVar 0) BinderInfo.implicit)

  let anonymousLetCtx := ({} : LocalContext).mkLetDecl anonymousId anonymousName nat zero true
  emit "nondep-anonymous-let" (anonymousLetCtx.mkLambda #[anonymousVar] anonymousVar)
    (Expr.letE anonymousName nat zero (mkBVar 0) true)
