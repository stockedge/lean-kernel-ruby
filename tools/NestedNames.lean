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

-- List の要素が関数の場合、展開して初めて cons の関数引数が見える。
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let tree := mkConst `FlagTree
  let reserved := Declaration.axiomDecl ⟨⟨`FlagTree.rec_1, [], u⟩, false⟩
  let .ok busy := base.addDeclCore 0 1000 reserved none | throwError "cannot reserve name"
  for (label, elem) in [("plain", tree), ("function", arrow (mkConst ``Nat) tree)] do
    let field := mkApp (mkConst ``List [.zero]) elem
    let node := Constructor.mk `FlagTree.node (arrow field tree)
    let decl := Declaration.inductDecl [] 0 [⟨`FlagTree, u, [node]⟩] false
    let .ok child := base.addDeclCore 0 1000 decl none | throwError "invalid tree"
    let .error (.alreadyDeclared snap _) := busy.addDeclCore 0 1000 decl none | throwError "expected collision"
    for (stage, env) in [("ok", child), ("collision", snap)] do
      let some (.inductInfo info) := env.find? `FlagTree | throwError "missing tree"
      IO.println s!"NESTNAME flags {label} {stage} {info.isRec} {info.isReflexive}"

-- 構築子がない場合、宇宙引数や安全性の誤りは復元後の再検査で初めて見える。
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let t := mkSort .one
  let tree := mkConst `NLTree
  for (name, unsafeFlag) in [(``List, false), (`GhostBag, false), (`UnsafeBag, true)] do
    let mut env := base
    if name != ``List then
      let family := Declaration.inductDecl [`u] 1 [⟨name, arrow t t, []⟩] unsafeFlag
      let .ok child := base.addDeclCore 0 10000 family none | throwError "container {name}"
      env := child
    for (label, us) in [("good", [Level.zero]), ("missing", []), ("extra", [.zero,.one]),
                        ("unknown", [.param `v])] do
      for (mode, arg) in [("plain", tree), ("negative", arrow tree tree)] do
        let node := arrow (mkApp (mkConst name us) arg) tree
        let decl := Declaration.inductDecl [] 0 [⟨`NLTree, t, [⟨`NLTree.node,node⟩]⟩] false
        let result := match env.addDeclCore 0 10000 decl none with
          | .ok _ => "ok"
          | .error (.other msg) => msg
          | .error _ => "unexpected"
        IO.println s!"NESTNAME levels {name} {label} {mode} {result}"
