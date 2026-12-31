import Lean
open Lean

private def mkFamily (name : Name) (type : Expr) (ctors : List Constructor := []) : InductiveType :=
  { name, type, ctors }

private def verdict (base : Environment) (decl : Declaration) : Bool :=
  (base.addDeclCore 1000000 1000 decl none).isOk

#eval show CoreM Unit from do
  let base ← getEnv
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let bool := mkConst ``Bool
  let s0 := mkSort Level.zero
  let s1 := mkSort Level.one
  let mkPi := fun (name : Name) (domain body : Expr) => mkForall name .default domain body
  let unary := mkFamily `IBoundUnary (mkForall `n .default nat s1)
    [{ name := `IBoundUnary.mk, type := mkForall `n .default nat (mkApp (mkConst `IBoundUnary) (mkBVar 0)) }]
  let index := mkFamily `IBoundIndex (mkForall `i .default nat s1)
    [{ name := `IBoundIndex.mk, type := mkApp (mkConst `IBoundIndex) zero }]
  let dependentIndexType := mkForall `n .default nat
    (mkForall `i .default (mkApp (mkConst ``Fin) (mkBVar 0)) s1)
  let dependentIndexCtor := mkForall `n .default nat
    (mkForall `i .default (mkApp (mkConst ``Fin) (mkBVar 0))
      (mkApp2 (mkConst `IBoundDependent) (mkBVar 1) (mkBVar 0)))
  let dependentIndex := mkFamily `IBoundDependent dependentIndexType
    [{ name := `IBoundDependent.mk, type := dependentIndexCtor }]
  let dependentParams := mkForall `n .default nat
    (mkForall `j .default (mkApp (mkConst ``Fin) (mkBVar 0))
      (mkForall `i .default (mkApp (mkConst ``Fin) (mkBVar 1)) s1))
  let dependentParamsCtor := mkForall `n .default nat
    (mkForall `j .default (mkApp (mkConst ``Fin) (mkBVar 0))
      (mkForall `i .default (mkApp (mkConst ``Fin) (mkBVar 1))
        (mkApp3 (mkConst `IBoundTwoParams) (mkBVar 2) (mkBVar 1) (mkBVar 0))))
  let dependentParamsFamily := mkFamily `IBoundTwoParams dependentParams
    [{ name := `IBoundTwoParams.mk, type := dependentParamsCtor }]
  let mutualType := mkForall `n .default nat s1
  let mutualA := mkFamily `IBoundMutualA mutualType
    [{ name := `IBoundMutualA.mk, type := mkForall `n .default nat (mkApp (mkConst `IBoundMutualA) (mkBVar 0)) }]
  let mutualB := mkFamily `IBoundMutualB mutualType
    [{ name := `IBoundMutualB.mk, type := mkForall `n .default nat (mkApp (mkConst `IBoundMutualB) (mkBVar 0)) }]
  let levelsU := mkSort (.param `u)
  let levelsV := mkSort (.param `v)
  let lvType := mkForall `α .implicit levelsU (mkSort (.param `u))
  let lvCtor := mkForall `α .implicit levelsU (mkApp (mkConst `IBoundLevel [.param `u]) (mkBVar 0))
  let levelFamily := mkFamily `IBoundLevel lvType [{ name := `IBoundLevel.mk, type := lvCtor }]
  let negName := `IBoundNegative
  let neg := mkConst negName
  let negType := mkForall `f .default (mkForall `x .default neg nat) neg
  let negFamily := mkFamily negName s1 [{ name := `IBoundNegative.mk, type := negType }]
  let badConstructor := mkFamily `IBoundBadCtor s1 [{ name := `IBoundBadCtor.mk, type := nat }]
  let nestedPositive := mkFamily `IBoundNestedPositive s1
    [{ name := `IBoundNestedPositive.mk,
       type := mkForall `xs .default (mkApp (mkConst ``List [Level.zero]) (mkConst `IBoundNestedPositive)) (mkConst `IBoundNestedPositive) }]
  let nestedNegative := mkFamily `IBoundNestedNegative s1
    [{ name := `IBoundNestedNegative.mk,
       type := mkForall `f .default (mkForall `x .default (mkConst `IBoundNestedNegative) nat) (mkConst `IBoundNestedNegative) }]
  let recursiveIndex := mkFamily `IBoundRecursiveIndex (mkForall `α .default s1 s1)
    [{ name := `IBoundRecursiveIndex.mk,
       type := mkForall `α .default s1
         (mkForall `x .default (mkApp (mkConst `IBoundRecursiveIndex) (mkBVar 0))
           (mkApp (mkConst `IBoundRecursiveIndex)
             (mkApp (mkConst `IBoundRecursiveIndex) (mkBVar 1)))) }]
  let fieldUniverseTooLarge := mkFamily `IBoundFieldUniverse s1
    [{ name := `IBoundFieldUniverse.mk, type := mkForall `x .default (mkSort 2) (mkConst `IBoundFieldUniverse) }]
  let propFieldUniverse := mkFamily `IBoundPropFieldUniverse s0
    [{ name := `IBoundPropFieldUniverse.mk, type := mkForall `x .default (mkSort 2) (mkConst `IBoundPropFieldUniverse) }]
  let imaxZeroFieldUniverse := mkFamily `IBoundIMaxZeroField (mkSort (.imax (.param `u) .zero))
    [{ name := `IBoundIMaxZeroField.mk, type := mkForall `x .default (mkSort 2)
         (mkConst `IBoundIMaxZeroField [.param `u]) }]
  let recursiveUniverseMismatch := mkFamily `IBoundRecursiveUniverse
    (mkForall `α .default (mkSort (.param `u)) (mkSort (.param `u)))
    [{ name := `IBoundRecursiveUniverse.mk,
       type := mkForall `α .default (mkSort (.param `u))
         (mkApp (mkConst `IBoundRecursiveUniverse [Level.succ (.param `u)]) (mkBVar 0)) }]
  let crossACtor := mkForall `b .default (mkConst `IBoundCrossB) (mkConst `IBoundCrossA)
  let crossBCtor := mkForall `a .default (mkConst `IBoundCrossA) (mkConst `IBoundCrossB)
  let crossMutual := [
    mkFamily `IBoundCrossA s1 [{ name := `IBoundCrossA.mk, type := crossACtor }],
    mkFamily `IBoundCrossB s1 [{ name := `IBoundCrossB.mk, type := crossBCtor }]
  ]
  let wrongParameter := mkFamily `IBoundWrongParameter (mkForall `n .default nat s1)
    [{ name := `IBoundWrongParameter.mk, type := mkApp (mkConst `IBoundWrongParameter) zero }]
  let mutualMismatch := [
    mkFamily `IBoundMismatchA (mkForall `n .default nat s1),
    mkFamily `IBoundMismatchB (mkForall `b .default bool s1)
  ]
  let mutualUniverseMismatch := [
    mkFamily `IBoundUniverseA s1,
    mkFamily `IBoundUniverseB s0
  ]
  let mutualIndexCounts := [
    mkFamily `IBoundIndexCountA (mkForall `n .default nat s1)
      [{ name := `IBoundIndexCountA.mk, type := mkForall `n .default nat (mkApp (mkConst `IBoundIndexCountA) (mkBVar 0)) }],
    mkFamily `IBoundIndexCountB (mkForall `n .default nat (mkForall `i .default nat s1))
      [{ name := `IBoundIndexCountB.mk, type := mkForall `n .default nat
          (mkForall `i .default nat (mkApp2 (mkConst `IBoundIndexCountB) (mkBVar 1) (mkBVar 0))) }]
  ]
  let cases : List (String × Declaration) := [
    ("unaryParamGood", .inductDecl [] 1 [unary] false),
    ("indexZeroCtor", .inductDecl [] 0 [index] false),
    ("indexDependentCtor", .inductDecl [] 1 [dependentIndex] false),
    ("twoParamsDependentIndex", .inductDecl [] 2 [dependentParamsFamily] false),
    ("missingParameter", .inductDecl [] 1 [index] false),
    ("wrongParameter", .inductDecl [] 1 [wrongParameter] false),
    ("badConstructorResult", .inductDecl [] 0 [badConstructor] false),
    ("nestedPositive", .inductDecl [] 0 [nestedPositive] false),
    ("nestedNegative", .inductDecl [] 0 [nestedNegative] false),
    ("crossMutual", .inductDecl [] 0 crossMutual false),
    ("negativeOccurrence", .inductDecl [] 0 [negFamily] false),
    ("recursiveOccurrenceInResultIndex", .inductDecl [] 0 [recursiveIndex] false),
    ("fieldUniverseTooLarge", .inductDecl [] 0 [fieldUniverseTooLarge] false),
    ("propAllowsLargeFieldUniverse", .inductDecl [] 0 [propFieldUniverse] false),
    ("imaxZeroAllowsLargeFieldUniverse", .inductDecl [`u] 0 [imaxZeroFieldUniverse] false),
    ("recursiveUniverseMismatch", .inductDecl [`u] 1 [recursiveUniverseMismatch] false),
    ("mutualSameParameters", .inductDecl [] 1 [mutualA, mutualB] false),
    ("mutualParameterMismatch", .inductDecl [] 1 mutualMismatch false),
    ("mutualDifferentIndexCounts", .inductDecl [] 1 mutualIndexCounts false),
    ("mutualUniverseMismatch", .inductDecl [] 0 mutualUniverseMismatch false),
    ("universeParamGood", .inductDecl [`u] 1 [levelFamily] false),
    ("universeParamMissing", .inductDecl [] 1 [levelFamily] false),
    ("universeParamsDifferentResults", .inductDecl [`u, `v] 0 [
      mkFamily `IBoundResultU (mkSort (.param `u)),
      mkFamily `IBoundResultV (mkSort (.param `v))
    ] false),
    ("mutualEmpty", .inductDecl [] 0 [] false),
    ("parameterCountTooLarge", .inductDecl [] 2 [unary] false),
    ("ctorDomainNotType", .inductDecl [] 0 [
      mkFamily `IBoundBadDomain s1 [{ name := `IBoundBadDomain.mk, type := mkForall `x .default zero (mkConst `IBoundBadDomain) }]
    ] false)
  ]
  for (label, declaration) in cases do
    IO.println s!"IBOUND {label} {verdict base declaration}"
