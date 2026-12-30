import Lean
open Lean

@[extern "lean_traversal_for_each_stats"]
opaque forEachStats (e : @& Expr) : UInt64

@[extern "lean_traversal_for_each_order"]
opaque forEachOrder (e : @& Expr) : UInt64

@[extern "lean_traversal_for_each_pruned_order"]
opaque forEachPrunedOrder (e : @& Expr) : UInt64

private def emit (label : String) (value : Bool) : IO Unit :=
  IO.println s!"TRAV {label} {value}"

unsafe def main : IO Unit := do
  let f := mkConst `f
  let a := mkConst `A
  let b := mkConst `B
  let c := mkConst `C
  let d := mkConst `D
  let term := mkAppN f #[mkBVar 2, mkBVar 1, mkBVar 0]
  let subs := #[a, b, c, d]
  let expectedRange := mkAppN f #[mkBVar 0, c, b]
  let expectedRevRange := mkAppN f #[mkBVar 0, b, c]
  emit "instantiateRange" (term.instantiateRange 1 3 subs == expectedRange)
  emit "instantiateRevRange" (term.instantiateRevRange 1 3 subs == expectedRevRange)

  let underBinder := Expr.lam `x (mkConst ``Nat)
    (mkAppN f #[mkBVar 2, mkBVar 1, mkBVar 0]) BinderInfo.default
  let expectedUnderBinder := Expr.lam `x (mkConst ``Nat)
    (mkAppN f #[b, a, mkBVar 0]) BinderInfo.default
  emit "instantiateUnderBinder" (underBinder.instantiate #[a, b] == expectedUnderBinder)

  let x := mkFVar { name := `x }
  let y := mkFVar { name := `y }
  let m := mkMVar { name := `m }
  let abstractInput := mkAppN f #[x, y, m]
  let abstractExpected := mkAppN f #[mkBVar 1, mkBVar 0, m]
  emit "abstractRange" (abstractInput.abstractRange 2 #[x, y, m] == abstractExpected)
  let duplicateExpected := mkAppN f #[mkBVar 0]
  let duplicateAbstract := (mkApp f x).abstract #[x, x]
  emit "abstractDuplicate" (duplicateAbstract == duplicateExpected)

  let partialApp := mkApp f a
  let root := mkApp partialApp b
  let replaced := root.replace fun e => if e == partialApp then some c else none
  emit "replacePrunesChildren" (replaced == mkApp c b)
  emit "findSeesPartialApplication" (root.find? (· == partialApp) == some partialApp)
  emit "findExtSkipsPartialApplication" ((root.findExt? (fun e => if e == partialApp then .found else .visit)) == none)
  emit "findExtDonePrunes" ((root.findExt? (fun e => if e == root then .done else .found)) == none)

  let nested := Expr.lam `x (mkConst ``Nat) (mkApp f (mkBVar 0)) BinderInfo.default
  let nestedStats := forEachStats nested
  emit "forEachNestedCount" ((nestedStats >>> 32).toNat == 5)
  emit "forEachNestedOffsets" ((nestedStats &&& 0xFFFFFFFF).toNat == 3)
  let shared := mkApp f a
  let dag := mkApp shared shared
  let dagStats := forEachStats dag
  emit "forEachSharedCount" ((dagStats >>> 32).toNat == 4)
  let sharedFVar := mkFVar { name := `shared }
  let fvarDag := mkApp2 f sharedFVar sharedFVar
  let fvarStats := forEachStats fvarDag
  emit "forEachSharedFVarCount" ((fvarStats >>> 32).toNat == 4)
  let constDag := mkApp2 f a a
  let constStats := forEachStats constDag
  emit "forEachAtomicConstCount" ((constStats >>> 32).toNat == 5)
  let repeated := Expr.lam `x shared shared BinderInfo.default
  let repeatedStats := forEachStats repeated
  emit "forEachScopeSensitiveCount" ((repeatedStats >>> 32).toNat == 7)
  emit "forEachScopeSensitiveOffsets" ((repeatedStats &&& 0xFFFFFFFF).toNat == 3)

  let partialRoot := mkApp (mkApp f a) b
  IO.println s!"TRAVSEQ partialApplications {forEachOrder partialRoot}"
  IO.println s!"TRAVSEQ earlyStop {forEachPrunedOrder partialRoot}"
  let openAtDepths := Expr.lam `x (mkConst ``Nat)
    (mkApp (Expr.lam `y (mkConst ``Nat) (mkBVar 1) BinderInfo.default) (mkBVar 0))
    BinderInfo.default
  IO.println s!"TRAVSEQ openAtDepths {forEachOrder openAtDepths}"
  let metadataProjection := Expr.mdata KVMap.empty
    (Expr.lam `x (mkConst ``Nat) (mkProj `P 0 (mkBVar 0)) BinderInfo.default)
  IO.println s!"TRAVSEQ metadataProjectionOffsets {forEachOrder metadataProjection}"
