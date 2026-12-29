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

-- 未知の定数で検査を止め、補助型が登録された直後の環境を観察する。
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let tree := mkConst `SnapTree
  let child := mkApp (mkConst ``List [.zero]) (mkApp tree (mkBVar 0))
  let node := mkForall `first .implicit u (arrow child (mkApp tree (mkBVar 1)))
  let later := mkForall `later .default u (arrow child (mkApp tree (mkBVar 1)))
  let bad := arrow u (mkConst `MissingSnap)
  let ctors := [Constructor.mk `SnapTree.node node, ⟨`SnapTree.later, later⟩, ⟨`SnapTree.bad, bad⟩]
  let decl := Declaration.inductDecl [] 1 [⟨`SnapTree, arrow u u, ctors⟩] false
  let .error (.unknownConstant env _) := base.addDeclCore 0 1000 decl none | throwError "expected failure"
  for name in [`SnapTree, `_nested.List_1] do
    let some (.inductInfo info) := env.find? name | throwError "missing {name}"
    let .forallE n _ _ bi := info.type | throwError "missing parameter"
    IO.println s!"NESTNAME snapshot {name} {n} {bi.isImplicit} {info.numNested} {info.isRec} {info.all} {info.ctors}"
