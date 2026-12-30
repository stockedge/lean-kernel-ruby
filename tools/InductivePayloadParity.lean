import Lean
open Lean

private def family (name : Name) (type : Expr) (ctors : List Constructor := []) (params := 0) : Declaration :=
  .inductDecl [] params [{ name, type, ctors }] false

#eval show CoreM Unit from do
  let env ← getEnv
  let nat := mkConst ``Nat
  let sort1 := mkSort Level.one
  let negName := `PayloadNeg
  let neg := mkConst negName
  let negativeField := mkForall `f .default (mkForall `x .default neg nat) neg
  let paramName := `PayloadParam
  let param := mkConst paramName
  let wrongParamCtor := mkForall `n .default nat (mkApp param (mkConst ``Nat.zero))
  let indexedBadResult := mkForall `i .default nat (mkConst ``Nat.zero)
  let dependentParamIndex := mkForall `α .implicit sort1
    (mkForall `i .default (mkBVar 0) (mkConst ``Nat.zero))
  let dependentParameterChain := mkForall `n .default nat
    (mkForall `j .default (mkApp (mkConst ``Fin) (mkBVar 0))
      (mkForall `i .default (mkApp (mkConst ``Fin) (mkBVar 1)) (mkConst ``Nat.zero)))
  let localResult := mkForall `i .default nat (mkBVar 0)
  let a := `PayloadA
  let b := `PayloadB
  let paramA := mkForall `n .default nat sort1
  let paramB := mkForall `b .default (mkConst ``Bool) sort1
  let cases : List (String × Declaration) := [
    ("badFamilyResult", family `PayloadBadResult (mkRawNatLit 0)),
    ("badFamilyResultIndex", family `PayloadBadResultIndex indexedBadResult),
    ("dependentParameterIndex", family `PayloadDependentIndex dependentParamIndex [] 1),
    ("dependentParameterChain", family `PayloadDependentChain dependentParameterChain [] 2),
    ("localResult", family `PayloadLocalResult localResult),
    ("badCtorResult", family `PayloadBadCtor sort1 [{ name := `PayloadBadCtor.mk, type := nat }]),
    ("negativeOccurrence", family negName sort1 [{ name := `PayloadNeg.mk, type := negativeField }]),
    ("badUniformParameter", family paramName paramA [{ name := `PayloadParam.mk, type := wrongParamCtor }] 1),
    ("parameterMismatch", .inductDecl [] 1 [
      { name := a, type := paramA, ctors := [] },
      { name := b, type := paramB, ctors := [] }
    ] false),
    ("tooManyParameters", family `PayloadTooMany sort1 [] 1)
  ]
  for (label, decl) in cases do
    let result := env.addDeclCore 1000000 1000 decl none
    let kind := match result with
      | .ok _ => "ok"
      | .error (.other _) => "other"
      | .error (.declTypeMismatch ..) => "declTypeMismatch"
      | .error (.alreadyDeclared ..) => "alreadyDeclared"
      | .error (.unknownConstant ..) => "unknownConstant"
      | .error (.typeExpected ..) => "typeExpected"
      | .error (.letTypeMismatch ..) => "letTypeMismatch"
      | .error (.exprTypeMismatch ..) => "exprTypeMismatch"
      | .error (.appTypeMismatch ..) => "appTypeMismatch"
      | .error (.invalidProj ..) => "invalidProj"
      | .error _ => "otherError"
    let payload := match result with
      | .error (.other msg) => msg
      | .error (.typeExpected errorEnv ctx expr) =>
        let ids := ctx.getFVarIds.toList
        let familyName := match label with
          | "badFamilyResult" => `PayloadBadResult
          | "badFamilyResultIndex" => `PayloadBadResultIndex
          | "dependentParameterIndex" => `PayloadDependentIndex
          | "dependentParameterChain" => `PayloadDependentChain
          | "localResult" => `PayloadLocalResult
          | _ => `PayloadUnknown
        let names := ids.map (fun id => toString (ctx.get! id).userName)
        let typeShapes := ids.map fun id =>
          let type := (ctx.get! id).type
          if type == nat then "Nat"
          else if type == sort1 then "Sort1"
          else if ids.head?.map (fun first => type == mkApp (mkConst ``Fin) (mkFVar first)) == some true then "FinFirst"
          else if ids.head?.map (fun first => type == mkFVar first) == some true then "first"
          else if ids[1]?.map (fun second => type == mkFVar second) == some true then "second"
          else "other"
        let exprShape := if expr == mkRawNatLit 0 then "raw0"
          else if expr == mkConst ``Nat.zero then "Nat.zero"
          else if ids.getLast?.map mkFVar == some expr then "last"
          else "other"
        (Json.mkObj [
          ("ctx", toJson names),
          ("ctxTypes", toJson typeShapes),
          ("expr", toJson exprShape),
          ("envNat", toJson (errorEnv.find? ``Nat).isSome),
          ("envFamilyAbsent", toJson (errorEnv.find? familyName).isNone)
        ]).compress
      | .error _ => "unhandledPayload"
      | .ok _ => ""
    IO.println s!"INDPAY {label} {kind} {toJson payload |>.compress}"
