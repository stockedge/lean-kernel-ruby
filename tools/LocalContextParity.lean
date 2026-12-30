import Lean
open Lean

private def emit (label : String) (env : Environment) (ctx : LocalContext)
    (term expectedType expectedWhnf other : Expr) : IO Unit := do
  let checkOk := match Kernel.check env ctx term with
    | .ok actual => actual == expectedType
    | .error _ => false
  let whnfOk := match Kernel.whnf env ctx term with
    | .ok actual => actual == expectedWhnf
    | .error _ => false
  let eqOk := Kernel.isDefEqGuarded env ctx term other
  IO.println s!"LCTX {label} {checkOk} {whnfOk} {eqOk}"

private def emitUnknown (env : Environment) (x : Expr) : IO Unit := do
  let checkOk := match Kernel.check env {} x with
    | .ok _ => false
    | .error _ => true
  let whnfOk := match Kernel.whnf env {} x with
    | .ok actual => actual == x
    | .error _ => false
  let eqOk := Kernel.isDefEqGuarded env {} x x
  IO.println s!"LCTX unknown {checkOk} {whnfOk} {eqOk}"

#eval show CoreM Unit from do
  let env ← getEnv
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let outerId : FVarId := ⟨`outerId⟩
  let innerId : FVarId := ⟨`innerId⟩
  let outer := mkFVar outerId
  let inner := mkFVar innerId
  let shadowed := ({} : LocalContext).mkLocalDecl outerId `x nat |>.mkLocalDecl innerId `x nat
  emit "shadowed" env shadowed inner nat inner outer

  let anonymousId : FVarId := ⟨Name.str Name.anonymous "internal.1"⟩
  let anonymous := mkFVar anonymousId
  let anonymousCtx := ({} : LocalContext).mkLocalDecl anonymousId Name.anonymous nat
  emit "anonymousInternal" env anonymousCtx anonymous nat anonymous anonymous
  emitUnknown env (mkFVar ⟨`notInContext⟩)

  for nondep in [false, true] do
    let id : FVarId := ⟨if nondep then `nondepLet else `dependentLet⟩
    let x := mkFVar id
    let ctx := ({} : LocalContext).mkLetDecl id `x nat zero nondep
    emit (if nondep then "letNondep" else "letDependent") env ctx x nat zero zero

  let tId : FVarId := ⟨`typeLocal⟩
  let xId : FVarId := ⟨`valueLocal⟩
  let yId : FVarId := ⟨`letLocal⟩
  let t := mkFVar tId
  let x := mkFVar xId
  let y := mkFVar yId
  let dependent := ({} : LocalContext).mkLocalDecl tId `T (mkSort Level.one)
    |>.mkLocalDecl xId `x t
    |>.mkLetDecl yId `y t x true
  emit "dependentLet" env dependent y t x x

  let pairName := `LocalPair
  let ctorName := `LocalPair.mk
  let pairType := mkConst pairName
  let ctorType := mkForall `left BinderInfo.default nat
    (mkForall `right BinderInfo.default nat pairType)
  let declaration := Declaration.inductDecl [] 0
    [{ name := pairName, type := mkSort Level.one,
       ctors := [{ name := ctorName, type := ctorType }] }] false
  let env ← ofExceptKernelException (env.addDeclCore 0 0 declaration none)
  let pairId : FVarId := ⟨`pairLocal⟩
  let pair := mkFVar pairId
  let pairCtx := ({} : LocalContext).mkLocalDecl pairId `p pairType
  let first := Expr.proj pairName 0 pair
  emit "projectionLocal" env pairCtx first nat first first
  let projLetId : FVarId := ⟨`projectionLet⟩
  let projLet := mkFVar projLetId
  let projectedCtx := pairCtx.mkLetDecl projLetId `field nat first false
  emit "projectionLet" env projectedCtx projLet nat first first
  let invalid := Expr.proj pairName 2 pair
  let invalidCheck := match Kernel.check env pairCtx invalid with
    | .error _ => true
    | .ok _ => false
  let invalidWhnfUnchanged := match Kernel.whnf env pairCtx invalid with
    | .ok actual => actual == invalid
    | .error _ => false
  let invalidEq := Kernel.isDefEqGuarded env pairCtx invalid invalid
  let invalidVsValidEq := Kernel.isDefEqGuarded env pairCtx invalid first
  IO.println s!"LCTX projectionInvalid {invalidCheck} {invalidWhnfUnchanged} {invalidEq}"
  IO.println s!"LCTX projectionInvalidVsValid {invalidCheck} {invalidWhnfUnchanged} {invalidVsValidEq}"
