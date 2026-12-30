import Lean.CoreM
open Lean

private def arrow (a b : Expr) := mkForall `x .default a b
private def verdict (env : Kernel.Environment) (decl : Declaration) : String :=
  match env.addDeclCore 0 10000 decl none with
  | .ok _ => "ok"
  | .error (.alreadyDeclared _ n) => s!"duplicate:{n}"
  | .error _ => "rejected"
private def errorText (env : Kernel.Environment) (decl : Declaration) : String :=
  match env.addDeclCore 0 10000 decl none with
  | .error (.other msg) => msg
  | .error _ => "non-message kernel error"
  | .ok _ => "accepted"

#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let nat := mkConst ``Nat
  let tree := mkConst `PosTree
  let badPos := Declaration.inductDecl [] 0
    [⟨`PosTree, u, [⟨`PosTree.mk, arrow (arrow tree nat) tree⟩]⟩] false
  IO.println s!"INDVAL positivity {verdict base badPos}"

  let u2 := mkSort (.succ .one)
  let nested := mkApp (mkConst ``List [.one]) (mkConst `ListTree)
  let goodPos := Declaration.inductDecl [] 0
    [⟨`ListTree, u2, [⟨`ListTree.mk, arrow nested (mkConst `ListTree)⟩]⟩] false
  IO.println s!"INDVAL nested_positive {verdict base goodPos}"

  let param := mkConst `Uniform
  let nonuniform := mkForall `A .implicit u
    (mkForall `x .default (mkApp param nat) (mkApp param (mkBVar 1)))
  let badParam := Declaration.inductDecl [] 1
    [⟨`Uniform, arrow u u, [⟨`Uniform.mk, nonuniform⟩]⟩] false
  IO.println s!"INDVAL uniform_parameter {verdict base badParam}"

  let left := mkConst `MutLeft
  let right := mkConst `MutRight
  let dup := Declaration.inductDecl [] 0
    [⟨`MutLeft, u, [⟨`MutShared.mk, left⟩]⟩,
     ⟨`MutRight, u, [⟨`MutShared.mk, right⟩]⟩] false
  IO.println s!"INDVAL mutual_ctor_collision {verdict base dup}"

  let wrongReturn := Declaration.inductDecl [] 0
    [⟨`MutRetLeft, u, [⟨`MutRetLeft.mk, mkConst `MutRetRight⟩]⟩,
     ⟨`MutRetRight, u, [⟨`MutRetRight.mk, mkConst `MutRetRight⟩]⟩] false
  IO.println s!"INDVAL mutual_return {verdict base wrongReturn}"

  let recCollision := Declaration.inductDecl [] 0
    [⟨`RecCollision, u, [⟨`RecCollision.rec, mkConst `RecCollision⟩]⟩] false
  IO.println s!"INDVAL recursor_collision {verdict base recCollision}"

  let tagDecl := Declaration.axiomDecl ⟨⟨`IndexTag, [], arrow u nat⟩, false⟩
  let .ok tagged := base.addDeclCore 0 10000 tagDecl none | throwError "failed to add index tag"
  let recursiveIndex := mkConst `IndexRecursive
  let badIndexCtor := mkForall `n .default nat
    (mkForall `child .default
      (mkApp recursiveIndex (mkApp (mkConst `IndexTag) (mkApp recursiveIndex (mkBVar 0))))
      (mkApp recursiveIndex (mkBVar 1)))
  let badIndex := Declaration.inductDecl [] 0
    [⟨`IndexRecursive, arrow nat u, [⟨`IndexRecursive.mk, badIndexCtor⟩]⟩] false
  IO.println s!"INDVAL recursive_index_occurrence {verdict tagged badIndex}"
  IO.println s!"INDVAL recursive_index_reason {errorText tagged badIndex}"

  let directIndex := mkConst `IndexDirect
  let directIndexCtor := mkForall `n .default nat
    (mkForall `child .default (mkApp directIndex (mkBVar 0)) (mkApp directIndex (mkBVar 1)))
  let direct := Declaration.inductDecl [] 0
    [⟨`IndexDirect, arrow nat u, [⟨`IndexDirect.mk, directIndexCtor⟩]⟩] false
  IO.println s!"INDVAL recursive_index_direct {verdict base direct}"

  let unsafeBad := Declaration.inductDecl [] 0
    [⟨`UnsafePos, u, [⟨`UnsafePos.mk, arrow (arrow (mkConst `UnsafePos) nat) (mkConst `UnsafePos)⟩]⟩] true
  IO.println s!"INDVAL unsafe_positivity {verdict base unsafeBad}"
