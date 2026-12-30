import Lean.Expr

open Lean

unsafe def main : IO Unit := do
  let nat := mkConst ``Nat
  let z := mkConst ``Nat.zero
  let u := Level.param `u
  let nameAB := Name.str (Name.str .anonymous "a") "b"
  let nameQuoted := Name.num (Name.str .anonymous "a.b") 2
  let nameQuotedString := Name.str (Name.str .anonymous "a.b") "2"
  let nMVar : Name := Name.str .anonymous "levelMVar"
  let lvMVar := Level.mvar ⟨nMVar⟩
  let x := mkBVar 3
  let freeId : FVarId := ⟨`freeX⟩
  let metaId : MVarId := ⟨`metaX⟩
  let fvar := mkFVar freeId
  let mvar := mkMVar metaId
  let lamDefault := mkLambda `x .default nat (mkBVar 0)
  let lamTagged := mkLambda `renamed .strictImplicit nat (mkBVar 0)
  let piTerm := mkForall `x .implicit nat (mkBVar 0)
  let letDep := mkLet `x nat (mkRawNatLit 3) (mkApp (mkConst ``Nat.succ) (mkBVar 0)) false
  let letNondep := mkLet `x nat (mkRawNatLit 3) (mkApp (mkConst ``Nat.succ) (mkBVar 0)) true
  let quotedConst := mkConst nameQuoted
  let examples : Array (String × Expr) := #[
    ("bvar", x),
    ("sortZero", mkSort Level.zero),
    ("sortParam", mkSort u),
    ("sortMax", mkSort (.max u (.succ Level.zero))),
    ("sortMVar", mkSort lvMVar),
    ("constSimple", mkConst nameAB),
    ("constLevels", mkConst ``Array [u, .imax u (.succ Level.zero)]),
    ("constQuotedNumeric", quotedConst),
    ("constQuotedStringNumber", mkConst nameQuotedString),
    ("fvar", fvar),
    ("mvar", mvar),
    ("app", mkApp (mkConst ``Nat.succ) z),
    ("lambda", lamDefault),
    ("lambdaTagged", lamTagged),
    ("pi", piTerm),
    ("letDep", letDep),
    ("letNondep", letNondep),
    ("natSmall", mkRawNatLit 42),
    ("natBig", mkRawNatLit ((2^65) + 123)),
    ("stringEmpty", mkStrLit ""),
    ("stringUnicode", mkStrLit "λ雪🙂"),
    ("mdataEmpty", mkMData {} z),
    ("mdataPayload", mkMData (MData.empty.insert `source (DataValue.ofString "unit-test")) z),
    ("projection", mkProj ``Prod 1 (mkConst ``Prod.mk [Level.zero, Level.zero])),
    ("nested", mkAppN (mkLambda `a .default nat (mkLambda `b .default nat (mkBVar 1))) #[z, mkRawNatLit 9])
  ]
  for (label, expr) in examples do
    IO.println s!"EXPRHASH {label} {hash expr}"
  IO.println s!"LEVELHASH parameter {hash u}"
  IO.println s!"LEVELHASH metavariable {hash lvMVar}"
  IO.println s!"NAMEHASH anonymous {hash Name.anonymous}"
  IO.println s!"NAMEHASH hierarchical {hash nameAB}"
  IO.println s!"NAMEHASH quotedNumeric {hash nameQuoted}"
  IO.println s!"NAMEHASH quotedStringNumber {hash nameQuotedString}"
  IO.println s!"NAMEHASH freeX {hash (`freeX : Name)}"
  IO.println s!"NAMEHASH metaX {hash (`metaX : Name)}"
  IO.println s!"NAMEHASH levelMVar {hash nMVar}"
  IO.println s!"IDHASH fvar {hash freeId}"
  IO.println s!"IDHASH mvar {hash metaId}"
  IO.println s!"IDHASH levelMVar {hash (LevelMVarId.mk nMVar)}"
