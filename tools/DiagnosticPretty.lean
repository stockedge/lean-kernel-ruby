import Lean.CoreM
open Lean

def PrettyNatProp (n : Nat) : Prop := n = n

private def emitDeclMismatch (label : String) (type : Expr) (levels : List Name := []) : CoreM Unit := do
  let env ← getEnv
  let decl := Declaration.defnDecl {
    name := `PrettyProbe, levelParams := levels, type,
    value := mkConst ``Nat, hints := .opaque, safety := .safe
  }
  match env.addDeclCore 1000000 1000 decl none with
  | .error error =>
    let message ← error.toMessageData (← getOptions) |>.toString
    IO.println ("MESSAGE " ++ label ++ " " ++ (toJson message).compress)
  | .ok _ => throwError "expected declaration mismatch: {label}"

private def emitCheckError (label : String) (term : Expr) : CoreM Unit := do
  match Kernel.check (← getEnv) {} term with
  | .error error =>
    let message ← error.toMessageData (← getOptions) |>.toString
    IO.println ("MESSAGE " ++ label ++ " " ++ (toJson message).compress)
  | .ok _ => throwError "expected check error: {label}"

#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let x := mkBVar 0
  let eqNat (left right : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) n left right
  let reflexive := eqNat x x
  let zero := mkRawNatLit 0
  let one := mkRawNatLit 1
  emitDeclMismatch "piNamedNondep" (mkForall `x .default n (eqNat zero zero))
  emitDeclMismatch "piNamedFunction" (mkForall `x .default n n)
  emitDeclMismatch "piTrue" (mkForall `x .default n (mkConst ``True))
  emitDeclMismatch "piCustomPredicate"
    (mkForall `x .default n (mkApp (mkConst ``PrettyNatProp) (mkBVar 0)))
  emitDeclMismatch "piAnonymousNondep" (mkForall `_ .default n (eqNat zero zero))
  emitDeclMismatch "piDependent" (mkForall `x .default n reflexive)
  emitDeclMismatch "piAnonymousDependent" (mkForall `_ .default n reflexive)
  emitDeclMismatch "piImplicit" (mkForall `x .implicit n reflexive)
  emitDeclMismatch "piStrictImplicit" (mkForall `x .strictImplicit n reflexive)
  emitDeclMismatch "piInstanceImplicit" (mkForall `x .instImplicit n reflexive)
  emitDeclMismatch "piShadow"
    (mkForall `x .default n (mkForall `x .implicit n (eqNat (mkBVar 0) (mkBVar 0))))
  emitDeclMismatch "piShadowOuterUse"
    (mkForall `x .default (mkSort .one) (mkForall `x .default (mkBVar 0) (mkBVar 1)))
  let level := .max (.param `u) (.succ (.param `v))
  let alphaType := mkSort level
  let alphaEq := mkApp3 (mkConst ``Eq [.succ level]) alphaType (mkBVar 0) (mkBVar 0)
  emitDeclMismatch "universeMixed" (mkForall `α .default alphaType alphaEq) [`u, `v]

  let appliedFunction := mkApp (mkApp (mkConst ``Nat.succ) zero) one
  emitCheckError "compoundApplicationHead" appliedFunction
  let lambdaHead := mkApp (mkLambda `x .default n n) zero
  emitCheckError "lambdaApplicationHead" (mkApp lambdaHead one)
  let anonymousLambdaHead := mkApp (mkLambda `_ .default n (mkBVar 0)) zero
  emitCheckError "lambdaAnonymousHead" (mkApp anonymousLambdaHead one)
  for (label, info) in [("lambdaImplicitHead", BinderInfo.implicit),
                        ("lambdaStrictImplicitHead", .strictImplicit),
                        ("lambdaInstanceImplicitHead", .instImplicit)] do
    let head := mkApp (mkLambda `x info n n) zero
    emitCheckError label (mkApp head one)
  let letHead := mkApp (mkLet `x n zero n) zero
  emitCheckError "letApplicationHead" (mkApp letHead one)
  let nestedArgument := mkApp (mkApp (mkConst ``Nat.succ) zero) (mkApp (mkConst ``Nat.succ) zero)
  emitCheckError "compoundApplicationArgument" nestedArgument
