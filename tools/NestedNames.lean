import Lean.CoreM
open Lean

private def arrow (a b : Expr) := mkForall `x .default a b

#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let tree := mkConst `NameTree
  let cases := [("simple", `BagTest, `BagTest.mk), ("external", `BagTest, `makeBag),
                ("dotted", `«Bag.Test», `«Bag.Test».mk), ("root", Name.anonymous, `UniqueMK),
                ("similar", `BagTest, `BagTestX.mk), ("deep", `BagTest, `BagTest.More.mk),
                ("quoted", `BagTest, `«BagTest.mk»), ("number", Name.num `BagTest 3, Name.str (Name.num `BagTest 3) "mk")]
  for (label, name, ctor) in cases do
    let bag := mkConst name
    let mk := Constructor.mk ctor (arrow u (arrow (mkBVar 0) (mkApp bag (mkBVar 1))))
    let decl := Declaration.inductDecl [] 1 [⟨name, arrow u u, [mk]⟩] false
    let .ok env := base.addDeclCore 0 1000 decl none | throwError "invalid container {name}"
    for (mode, arg) in [("normal", tree), ("negative", arrow tree (mkConst ``Nat))] do
      let node := Constructor.mk `NameTree.mk (arrow (mkApp bag arg) tree)
      let nested := Declaration.inductDecl [] 0 [⟨`NameTree, u, [node]⟩] false
      let answer := match env.addDeclCore 0 1000 nested none with
        | .ok _ => "ok"
        | .error (.alreadyDeclared _ n) => s!"duplicate {n}"
        | .error (.other msg) => msg
        | .error _ => "other"
      IO.println s!"NESTNAME {label} {mode} {answer}"
