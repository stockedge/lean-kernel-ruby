import Lean.CoreM
open Lean

private def arrow (a b : Expr) := mkForall `x .default a b

#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let tree := mkConst `NameTree
  let scopedBag := addMacroScope `Demo `BagTest 42
  let cases := [("simple", `BagTest, `BagTest.mk), ("external", `BagTest, `makeBag),
                ("dotted", `«Bag.Test», `«Bag.Test».mk), ("root", Name.anonymous, `UniqueMK),
                ("similar", `BagTest, `BagTestX.mk), ("deep", `BagTest, `BagTest.More.mk),
                ("quoted", `BagTest, `«BagTest.mk»), ("number", Name.num `BagTest 3, Name.str (Name.num `BagTest 3) "mk"),
                ("scoped", scopedBag, Name.str scopedBag "mk")]
  for (label, name, ctor) in cases do
    let bag := mkConst name
    let mk := Constructor.mk ctor (arrow u (arrow (mkBVar 0) (mkApp bag (mkBVar 1))))
    let decl := Declaration.inductDecl [] 1 [⟨name, arrow u u, [mk]⟩] false
    let .ok env := base.addDeclCore 0 1000 decl none | throwError "invalid container {name}"
    let modes := [("normal", tree), ("negative", arrow tree (mkConst ``Nat))]
    for (mode, arg) in modes ++ (if name == scopedBag then [("collision", tree)] else []) do
      let mut current := env
      if mode == "collision" then
        let occupied := Name.str (addMacroScope `Demo `_nested.BagTest_1 42) "mk"
        let ax := Declaration.axiomDecl ⟨⟨occupied, [], u⟩, false⟩
        let .ok busy := env.addDeclCore 0 1000 ax none | throwError "invalid axiom"
        current := busy
      let node := Constructor.mk `NameTree.mk (arrow (mkApp bag arg) tree)
      let nested := Declaration.inductDecl [] 0 [⟨`NameTree, u, [node]⟩] false
      let answer := match current.addDeclCore 0 1000 nested none with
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

-- 例外が持つ環境を次の宣言の入力にする。型の登録と構成子の登録の間も観察する。
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let reserved := Declaration.axiomDecl ⟨⟨`SnapBox.rec_1, [], u⟩, false⟩
  let .ok busy := base.addDeclCore 0 1000 reserved none | throwError "cannot reserve name"
  let box := mkConst `SnapBox
  let children := mkApp (mkConst ``List [.zero]) (mkApp box (mkBVar 0))
  let node := arrow u (arrow children (mkApp box (mkBVar 1)))
  let mkBox := fun body => Declaration.inductDecl [] 1
    [⟨`SnapBox, arrow u u, [⟨`SnapBox.node, body⟩]⟩] false
  let .error (.alreadyDeclared late _) := busy.addDeclCore 0 1000 (mkBox node) none
    | throwError "expected collision"
  let bad := arrow u (mkConst `MissingResult)
  let .error (.unknownConstant early _) := busy.addDeclCore 0 1000 (mkBox bad) none
    | throwError "expected missing result"
  let tree := mkConst `NextTree
  let ctor := Constructor.mk `NextTree.node (arrow (mkApp box tree) tree)
  let decl := Declaration.inductDecl [] 0 [⟨`NextTree, u, [ctor]⟩] false
  for (stage, env) in [("early", early), ("late", late)] do
    let result ← match env.addDeclCore 0 1000 decl none with
      | .ok child => do
        let some (.inductInfo info) := child.find? `NextTree | throwError "missing tree"
        pure s!"ok {info.numNested}"
      | .error (.unknownConstant _ n) => pure s!"missing {n}"
      | .error (.other msg) => pure msg
      | _ => throwError "unexpected result"
    IO.println s!"NESTNAME reuse {stage} {result}"
    let subject := mkApp box (mkConst ``Nat)
    let ax := Declaration.axiomDecl ⟨⟨`sampleBox, [], subject⟩, false⟩
    let .ok extended := env.addDeclCore 0 1000 ax none | throwError "invalid sample"
    let projection := mkProj `SnapBox 0 (mkConst `sampleBox)
    let probe := Declaration.defnDecl {
      name := `getChildren, levelParams := [], type := mkApp (mkConst ``List [.zero]) subject
      value := projection, hints := .opaque, safety := .safe }
    let answer ← match extended.addDeclCore 0 1000 probe none with
      | .ok _ => pure "ok"
      | .error (.unknownConstant _ n) => pure s!"missing {n}"
      | _ => throwError "unexpected projection result"
    IO.println s!"NESTNAME projection {stage} {answer}"
  let selfType := mkConst `SelfBox
  let field := mkProj `SelfBox 0 (mkBVar 0)
  let selfCtor := Constructor.mk `SelfBox.mk (arrow selfType (arrow field selfType))
  let selfDecl := Declaration.inductDecl [] 0 [⟨`SelfBox, u, [selfCtor]⟩] false
  let .error (.unknownConstant _ missing) := base.addDeclCore 0 1000 selfDecl none
    | throwError "expected missing constructor"
  IO.println s!"NESTNAME projection self missing {missing}"

-- 相互宣言が構成子の登録途中で止まったとき、登録済みの構造体を比較する。
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let u := mkSort .one
  let box := mkConst `EtaBox
  let other := mkConst `EtaOther
  let ax := fun n t => Declaration.axiomDecl ⟨⟨n, [], t⟩, false⟩
  for mode in ["early", "unit", "field", "eta"] do
    let hasField := mode == "field" || mode == "eta"
    let ctor := if hasField then arrow (mkConst ``Nat) box else box
    let last := if mode == "early" then mkConst `MissingResult else other
    let group := Declaration.inductDecl [] 0 [
      ⟨`EtaBox, u, [⟨`EtaBox.mk, ctor⟩]⟩, ⟨`EtaOther, u, [⟨`EtaBox.mk, last⟩]⟩] false
    let mut env ← match base.addDeclCore 0 1000 group none with
      | .error (.alreadyDeclared snap _) | .error (.unknownConstant snap _) => pure snap
      | _ => throwError "expected partial group"
    let x := mkConst `etaX
    let y := if mode == "eta" then mkApp (mkConst `EtaBox.mk) (mkProj `EtaBox 0 x)
             else mkConst `etaY
    let p := mkConst `etaP
    for decl in [ax `etaX box, ax `etaY box, ax `etaP (arrow box u), ax `etaV (mkApp p x)] do
      let .ok next := env.addDeclCore 0 1000 decl none | throwError "cannot extend snapshot"
      env := next
    let probe := Declaration.defnDecl {
      name := `etaW, levelParams := [], type := mkApp p y, value := mkConst `etaV
      hints := .opaque, safety := .safe }
    let result ← match env.addDeclCore 0 1000 probe none with
      | .ok _ => pure "ok"
      | .error (.unknownConstant _ n) => pure s!"missing {n}"
      | .error (.declTypeMismatch ..) => pure "mismatch"
      | _ => throwError "unexpected comparison result"
    IO.println s!"NESTNAME eta {mode} {result}"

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

-- 二つの異なる誤りを隠し、復元後にどちらを先に検査するかを見る。
#eval show CoreM Unit from do
  let t := mkSort .one
  let tree := mkConst `OrderTree
  let mut env := (← getEnv).toKernelEnv
  let bags := [`BagA, `BagB, .str .anonymous "箱", `LongContainer, `NS.Bag]
  for bag in bags do
    let family := Declaration.inductDecl [] 1 [⟨bag, arrow t t, []⟩] false
    let .ok next := env.addDeclCore 0 10000 family none | throwError "container {bag}"
    env := next
  for a in bags do
    for b in bags do
      let field := fun name missing => mkApp (mkConst name) (mkApp (mkConst missing) tree)
      let node := arrow (field a `AbsentA) (arrow (field b `AbsentB) tree)
      let decl := Declaration.inductDecl [] 0 [⟨`OrderTree, t, [⟨`OrderTree.node,node⟩]⟩] false
      let .error (.unknownConstant _ culprit) := env.addDeclCore 0 10000 decl none
        | throwError "unexpected {a} {b}"
      IO.println s!"NESTNAME order {a} {b} {culprit}"

#eval show IO Unit from do
  let names := [Name.anonymous, `_nested.BagA_1, `_nested.BagA_2, Name.num `A 3,
                Name.num `A (2^64), Name.str .anonymous "12345678", Name.str .anonymous "箱"]
  for n in names do
    IO.println s!"NESTNAME hash {n} {n.hash}"

-- kernel_exception の文字列に書かれる名前と、環境のキーを区別する。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let u := mkSort .one
  let tree := mkConst `DiagTree
  for part in ["a.b", "", "42", "a»b", "~#%BB", "箱"] do
    let n := Name.str `Diag part
    let ctor := Constructor.mk n tree
    let induct := fun cs => Declaration.inductDecl [] 0 [⟨`DiagTree, u, cs⟩] false
    let cases := [
      ("duplicate", induct [ctor, ctor]),
      ("return", induct [⟨n, mkConst ``Nat⟩]),
      ("large", induct [⟨n, arrow u tree⟩]),
      ("reserved", induct [⟨n, mkConst `_nested.X⟩]),
      ("level", Declaration.axiomDecl ⟨⟨`DiagA, [], mkSort (.param n)⟩, false⟩),
      ("repeat", Declaration.axiomDecl ⟨⟨`DiagA, [n,n], u⟩, false⟩)]
    for (label, decl) in cases do
      let .error (.other msg) := env.addDeclCore 0 1000 decl none
        | throwError "expected kernel message for {label} {n}"
      IO.println s!"NESTNAME diagnostic {label} {msg}"
