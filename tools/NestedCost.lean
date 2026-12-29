import Lean.CoreM
open Lean

inductive CostBox (α : Type) : Nat → Type where
  | pack : α → CostBox α Nat.zero

private def minimumBudget (env : Environment) (decl : Declaration) : IO Nat := do
  let mut low := 0
  let mut high := 65536
  while low + 1 < high do
    let mid := (low + high) / 2
    let result := (Task.spawn (prio := .dedicated) fun _ =>
      env.addDeclCore mid.toUSize 10000 decl none).get
    match result with
    | .ok _ => high := mid
    | .error .deterministicTimeout => low := mid
    | .error _ => throw (IO.userError "invalid declaration")
  if high == 65536 then throw (IO.userError "upper bound too low")
  return high

#eval show CoreM Unit from do
  let env ← getEnv
  let tree := mkConst `CostTree
  let list := fun t => mkApp (mkConst ``List [.zero]) t
  let arrow := fun a b => mkForall `x .default a b
  for (label, field) in [("plain", tree), ("list", list tree), ("deep", list (list tree)),
      ("fn", arrow (mkConst ``Nat) (list tree))] do
    let ctor := Constructor.mk `CostTree.mk (arrow field tree)
    let decl := Declaration.inductDecl [] 0 [⟨`CostTree, mkSort .one, [ctor]⟩] false
    IO.println s!"NESTCOST {label} {← minimumBudget env decl}"
  let type := mkSort .one
  let applied := mkApp tree (mkBVar 0)
  let ctor := Constructor.mk `CostTree.mk (arrow type (arrow (list applied) (mkApp tree (mkBVar 1))))
  let decl := Declaration.inductDecl [] 1 [⟨`CostTree, arrow type type, [ctor]⟩] false
  IO.println s!"NESTCOST parameter {← minimumBudget env decl}"
  let pair := mkApp2 tree (mkBVar 1) (mkBVar 0)
  let fields := arrow (list pair) (mkApp2 tree (mkBVar 2) (mkBVar 1))
  let ctor := Constructor.mk `CostTree.mk (arrow type (arrow type fields))
  let decl := Declaration.inductDecl [] 2 [⟨`CostTree, arrow type (arrow type type), [ctor]⟩] false
  IO.println s!"NESTCOST pair {← minimumBudget env decl}"
  let indexed := mkApp2 (mkConst ``CostBox) tree (mkBVar 0)
  let ctor := Constructor.mk `CostTree.mk (arrow (mkConst ``Nat) (arrow indexed tree))
  let decl := Declaration.inductDecl [] 0 [⟨`CostTree, type, [ctor]⟩] false
  IO.println s!"NESTCOST indexed {← minimumBudget env decl}"
