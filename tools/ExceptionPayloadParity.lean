import Lean
open Lean

private def namesMatch (ctx : LocalContext) (expected : List Name) : Bool :=
  ctx.getFVarIds.toList.map (fun id => (ctx.get! id).userName) == expected

private def emit (label : String) (ok : Bool) : IO Unit :=
  IO.println s!"PAYLOAD {label} {ok}"

#eval show CoreM Unit from do
  let base ← getEnv
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0

  let dependent := mkLambda `T .implicit (mkSort .one)
    (mkLambda `x .default (mkBVar 0)
      (mkLet `y (mkBVar 1) (mkBVar 0) (mkApp (mkConst ``Nat.succ) (mkBVar 0))))
  let dependentOk := match Kernel.check base {} dependent with
    | .error (.appTypeMismatch env ctx application fnType actual) =>
      match ctx.getFVarIds with
      | #[t, x, y] =>
        namesMatch ctx [`T, `x, `y] && (ctx.get! t).binderInfo == .implicit &&
          (ctx.get! t).type == mkSort .one && (ctx.get! x).type == mkFVar t &&
          (ctx.get! y).type == mkFVar t && (ctx.get! y).value? == some (mkFVar x) &&
          application == mkApp (mkConst ``Nat.succ) (mkFVar y) &&
          fnType == mkForall `n .default nat nat && actual == mkFVar t &&
          (env.find? ``Nat).isSome && (env.find? `t).isNone
      | _ => false
    | _ => false
  emit "nestedApp" dependentOk

  let letMismatch := mkLambda `T .implicit (mkSort .one)
    (mkLambda `x .strictImplicit nat (mkLet `y nat (mkSort .zero) (mkBVar 0)))
  let letOk := match Kernel.check base {} letMismatch with
    | .error (.letTypeMismatch env ctx name given expected) =>
      match ctx.getFVarIds with
      | #[t, x] => namesMatch ctx [`T, `x] && name == `y &&
          (ctx.get! t).binderInfo == .implicit && (ctx.get! x).binderInfo == .strictImplicit &&
          (ctx.get! t).type == mkSort .one && (ctx.get! x).type == nat &&
          given == mkSort .one && expected == nat && (env.find? ``Nat).isSome
      | _ => false
    | _ => false
  emit "nestedLetMismatch" letOk

  let funMismatch := mkLambda `T .implicit (mkSort .one)
    (mkLambda `x .default nat (mkApp (mkBVar 0) zero))
  let funOk := match Kernel.check base {} funMismatch with
    | .error (.funExpected env ctx application) =>
      match ctx.getFVarIds with
      | #[t, x] => namesMatch ctx [`T, `x] && (ctx.get! t).type == mkSort .one &&
          (ctx.get! x).type == nat && application == mkApp (mkFVar x) zero &&
          (env.find? ``Nat).isSome
      | _ => false
    | _ => false
  emit "nestedFunExpected" funOk

  let typeMismatch := mkLambda `T .implicit (mkSort .one)
    (mkLambda `x .default nat (mkForall `z .default zero nat))
  let typeOk := match Kernel.check base {} typeMismatch with
    | .error (.typeExpected env ctx expr) =>
      namesMatch ctx [`T, `x] && expr == zero && (env.find? ``Nat).isSome
    | _ => false
  emit "nestedTypeExpected" typeOk

  let pairName := `PayloadPair
  let ctorType := mkForall `left .default nat (mkForall `right .default nat (mkConst pairName))
  let pairDecl := Declaration.inductDecl [] 0
    [{ name := pairName, type := mkSort .one,
       ctors := [{ name := `PayloadPair.mk, type := ctorType }] }] false
  let env ← ofExceptKernelException (base.addDeclCore 0 0 pairDecl none)
  let invalidProjection := mkLambda `p .implicit (mkConst pairName) (mkProj pairName 2 (mkBVar 0))
  let projectionOk := match Kernel.check env {} invalidProjection with
    | .error (.invalidProj errorEnv ctx projection) =>
      match ctx.getFVarIds with
      | #[p] => namesMatch ctx [`p] && (ctx.get! p).binderInfo == .implicit &&
          (ctx.get! p).type == mkConst pairName && projection == mkProj pairName 2 (mkFVar p) &&
          (errorEnv.find? pairName).isSome
      | _ => false
    | _ => false
  emit "nestedInvalidProjection" projectionOk
