import Lean.CoreM

open Lean

-- 相互宣言自体は受理される。補助型を作るときは全員の Π が構文上必要。
#eval show CoreM Unit from do
  let t := mkSort .one
  let family := mkForall `A .default t t
  let hidden := mkLet `X (mkSort (.succ .one)) t family
  let beta := mkApp (mkLambda `X .default (mkSort (.succ .one)) family) t
  let tail := mkForall `A .default t (mkLet `X (mkSort (.succ .one)) t t)
  for (label, second) in [("plain", family), ("let", hidden), ("beta", beta), ("tail", tail)] do
    let decl := Declaration.inductDecl [] 1 [⟨`First, family, []⟩, ⟨`Second, second, []⟩] false
    let .ok env := (← getEnv).toKernelEnv.addDeclCore 0 10000 decl none | throwError "base {label}"
    let tree := mkConst `Tree
    for name in [`First, `Second] do
      let node := mkForall `xs .default (mkApp (mkConst name) tree) tree
      let nested := Declaration.inductDecl [] 0 [⟨`Tree, t, [⟨`Tree.node, node⟩]⟩] false
      let result := match env.addDeclCore 0 10000 nested none with
        | .ok _ => "ok"
        | .error (.other msg) => msg
        | .error _ => "unexpected"
      IO.println s!"PARAM nestedHeader {label} {name} {result}"

-- エラボレータの補正を避け、宣言を直接カーネルに渡す。
private def bindParam (domain body : Expr) : Expr :=
  mkForall `x .default domain body

-- 無名の根には名前の成分がない。通常の再帰子も補助再帰子も直接そこに置く。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let root := Name.anonymous
  let t := mkConst root
  let nested := bindParam (mkApp (mkConst ``List [.zero]) t) t
  let occupied := Declaration.axiomDecl { name := `rec, levelParams := [], type := mkSort .one, isUnsafe := false }
  let .ok busy := env.addDeclCore 1000000 10000 occupied none | throwError "failed to reserve rec"
  for (label, parent, name, type) in [
      ("plain", env, `child, t), ("nested", env, `node, nested),
      ("ctor", env, `rec, t), ("same", env, root, t),
      ("reserved", busy, `child, t), ("quoted", env, .str .anonymous "[anonymous]", t)] do
    let decl := Declaration.inductDecl [] 0 [⟨root, mkSort .one, [⟨name, type⟩]⟩] false
    match parent.addDeclCore 1000000 10000 decl none with
    | .ok child =>
      let some (.recInfo info) := child.find? `rec | throwError "missing recursor"
      IO.println s!"PARAM root {label} {info.name} {info.numMotives} {(child.find? `rec_1).isSome}"
    | .error (.alreadyDeclared partialEnv n) =>
      IO.println s!"PARAM root {label} duplicate {n} {(partialEnv.find? root).isSome}"
    | .error _ => throwError "unexpected root result for {label}"

-- スコープ付きの型名に成分を足したとき、宣言名と分岐名の両方を確認する。
#eval show CoreM Unit from do
  let tree := addMacroScope `Demo `Tree 42
  let ctor := Name.str tree "mk"
  let decl := Declaration.inductDecl [] 0 [⟨tree, mkSort .one, [⟨ctor, mkConst tree⟩]⟩] false
  let .ok env := (← getEnv).toKernelEnv.addDeclCore 1000000 10000 decl none | throwError "scoped family"
  let some (.recInfo info) := env.find? (.str tree "rec") | throwError "missing scoped recursor"
  IO.println s!"PARAM scoped {exportName tree} {exportName info.name} {exportName info.type.bindingBody!.bindingName!}"

private def identityApp (type value : Expr) : Expr :=
  mkApp (mkLambda `z .default type (mkBVar 0)) value

private def probe (wrapDomain wrapArgument : Bool) : CoreM Unit := do
  let u := mkSort (.succ .zero)
  let a := mkBVar 0
  let family := bindParam u (bindParam a u)
  let domain := if wrapDomain then identityApp u a else a
  let x := if wrapArgument then identityApp (mkBVar 1) (mkBVar 0) else mkBVar 0
  let result := mkApp2 (mkConst `ProbeFamily) (mkBVar 1) x
  let ctor := Constructor.mk `ProbeFamily.mk (bindParam u (bindParam domain result))
  let decl := Declaration.inductDecl [] 2 [⟨`ProbeFamily, family, [ctor]⟩] false
  let outcome := (← getEnv).addDeclCore 1000000 1000 decl none
  IO.println s!"PARAM {wrapDomain} {wrapArgument} {outcome.isOk}"

#eval probe false false
#eval probe true false
#eval probe false true
#eval probe true true

axiom FieldWrapper : Type → Type

#eval show CoreM Unit from do
  let env ← getEnv
  let t := mkConst `FieldTree
  let n := mkConst ``Nat
  let u := mkSort .one
  let erase := mkLambda `x .default u n
  let erased := mkApp erase t
  let annotated := mkApp (mkConst ``outParam [.one]) (bindParam n t)
  let defaultVal := mkApp (mkLambda `a .default u (mkRawNatLit 0)) t
  let optional := mkApp2 (mkConst ``optParam [.one]) n defaultVal
  let mut deep := t
  for _ in [:2048] do
    deep := .mdata ⟨[(`flag, .ofBool true)]⟩ deep
  for (label, field, result) in [("wrapped", mkApp (mkConst ``FieldWrapper) t, t),
      ("deep", deep, t), ("deepNegative", bindParam deep n, t),
      ("annotated", annotated, t), ("optional", optional, t),
      ("negative", bindParam t n, t), ("erased", erased, t),
      ("negativeErased", bindParam erased n, t), ("universe", u, t),
      ("wrong", n, n), ("order", bindParam t n, n), ("positive", bindParam n t, t)] do
    let ctor := Constructor.mk `FieldTree.mk (bindParam n (bindParam field result))
    for flag in [false, true] do
      let decl := Declaration.inductDecl [] 0 [⟨`FieldTree, u, [ctor]⟩] flag
      let answer := match env.addDeclCore 1000000 100000 decl none with
        | .ok checked =>
          match checked.find? `FieldTree.rec, checked.find? `FieldTree with
          | some info, some (.inductInfo family) =>
            s!"ok {info.type.bindingBody!.bindingDomain!.getNumHeadForalls} {family.isRec} {family.isReflexive}"
          | _, _ => "missing recursor"
        | .error (.other msg) => msg
        | _ => "unexpected"
      IO.println s!"PARAM field {label} {flag} {answer}"

#eval show CoreM Unit from do
  let env ← getEnv
  let u := mkSort .one
  let n := mkConst ``Nat
  let plain := bindParam n u
  let high := mkSort (.succ .one)
  let beta := identityApp high plain
  let zeta := mkLet `t high plain (mkBVar 0)
  for (label, left, right) in [("betaFirst", beta, plain), ("betaSecond", plain, beta),
      ("letFirst", zeta, plain), ("letSecond", plain, zeta), ("short", plain, u),
      ("wrongDomain", plain, bindParam u u), ("wrongSort", plain, bindParam n high)] do
    let group := [InductiveType.mk `FirstFamily left [], InductiveType.mk `SecondFamily right []]
    let result := env.addDeclCore 1000000 1000 (.inductDecl [] 1 group false) none
    let answer := match result with
      | .ok _ => "ok"
      | .error (.other msg) => msg
      | _ => "unexpected"
    IO.println s!"PARAM header {label} {answer}"

-- 同じ二つの型パラメータを取る相互帰納型。第二の型では別表記を使う。
private def mutualProbe (different : Bool) : CoreM Unit := do
  let u := mkSort (.succ .zero)
  let first := bindParam u (bindParam (mkBVar 0) u)
  let secondDomain := if different then mkConst `Nat else identityApp u (mkBVar 0)
  let second := bindParam u (bindParam secondDomain u)
  let families := [InductiveType.mk `ProbeLeft first [], InductiveType.mk `ProbeRight second []]
  let decl := Declaration.inductDecl [] 2 families false
  let outcome := (← getEnv).addDeclCore 1000000 1000 decl none
  IO.println s!"PARAM mutual {different} {outcome.isOk}"

#eval mutualProbe false
#eval mutualProbe true

-- 相互再帰子でも、利用者の宇宙名と motive 用の fresh 名を保存する。
#eval show CoreM Unit from do
  let levels := [`u, `u_1]
  let left := InductiveType.mk `NameMutualLeft (mkSort (.succ (.param `u)))
    [⟨`NameMutualLeft.mk, bindParam (mkConst `NameMutualRight (levels.map Level.param))
      (mkConst `NameMutualLeft (levels.map Level.param))⟩]
  let right := InductiveType.mk `NameMutualRight (mkSort (.succ (.param `u)))
    [⟨`NameMutualRight.mk, bindParam (mkConst `NameMutualLeft (levels.map Level.param))
      (mkConst `NameMutualRight (levels.map Level.param))⟩]
  match (← getEnv).toKernelEnv.addDeclCore 1000000 1000
      (.inductDecl levels 0 [left, right] false) none with
  | .ok env =>
    for name in [`NameMutualLeft.rec, `NameMutualRight.rec] do
      let some info := env.find? name | throwError "missing mutual recursor {name}"
      IO.println s!"PARAM mutualLevels {name} {String.intercalate "," (info.levelParams.map (·.toString))}"
  | .error (.other msg) => throwError "mutual level names: {msg}"
  | .error _ => throwError "mutual level names: unexpected error"

-- 利用者の宇宙変数と、再帰子が追加する宇宙変数の衝突を調べる。
#eval show CoreM Unit from do
  for params in [[`u], [`u, `u_1], [`result], [`succ, `max, `imax], [`u, `u]] do
    let family := InductiveType.mk `FreshLevel (mkSort (.succ (.param params.head!)))
      [⟨`FreshLevel.mk, mkConst `FreshLevel (params.map Level.param)⟩]
    let decl := Declaration.inductDecl params 0 [family] false
    let env := (← getEnv).toKernelEnv
    let label := String.intercalate "," (params.map (·.toString))
    match env.addDeclCore 1000000 1000 decl none with
    | .ok next =>
      let some recInfo := next.find? `FreshLevel.rec | throwError "missing recursor"
      IO.println s!"PARAM fresh {label} {recInfo.levelParams.head!}"
      IO.println s!"PARAM freshLevels {label} {String.intercalate "," (recInfo.levelParams.map (·.toString))}"
    | .error _ =>
      IO.println s!"PARAM fresh {label} rejected"
      IO.println s!"PARAM freshLevels {label} rejected"

-- 相互帰納型の除去先が Prop に限られるかを、再帰子の宇宙引数の個数で確認する。
#eval show CoreM Unit from do
  for (label, levels, s) in [("prop", [], Level.zero), ("type", [], Level.succ .zero),
      ("variable", [`w], Level.param `w),
      ("maxOne", [`w], .max (.param `w) .one),
      ("imaxLeft", [`w], .imax .one (.param `w)),
      ("imaxRight", [`w], .imax (.param `w) .one),
      ("imaxZero", [`w], .imax (.param `w) (.max .zero .zero))] do
    let left := InductiveType.mk `FirstP (mkSort s) [⟨`FirstP.intro, mkConst `FirstP (levels.map Level.param)⟩]
    let right := InductiveType.mk `SecondP (mkSort s) []
    let env := (← getEnv).toKernelEnv
    let .ok next := env.addDeclCore 1000000 1000 (.inductDecl levels 0 [left, right] false) none
      | throwError "invalid mutual declaration {label}"
    let some info := next.find? `FirstP.rec | throwError "missing recursor"
    IO.println s!"PARAM elimination {label} {info.levelParams.length}"
    let .ok single := env.addDeclCore 1000000 1000 (.inductDecl levels 0 [left] false) none
      | throwError "invalid single declaration {label}"
    let some (.recInfo recInfo) := single.find? `FirstP.rec | throwError "missing single recursor"
    IO.println s!"PARAM single {label} {recInfo.levelParams.length} {recInfo.k}"

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let t := mkConst `Evidence
  let x := mkBVar 0
  let pred := bindParam n (mkSort .zero)
  for (label, domain, index) in [("visible", n, x), ("hidden", n, mkRawNatLit 0),
      ("computed", n, mkApp (mkConst ``Nat.succ) x),
      ("beta", n, identityApp n x), ("proof", mkConst ``True, mkRawNatLit 0)] do
    let ctor := Constructor.mk `Evidence.mk (bindParam domain (mkApp t index))
    let decl := Declaration.inductDecl [] 0 [⟨`Evidence, pred, [ctor]⟩] false
    let .ok checked := env.addDeclCore 1000000 1000 decl none | throwError "bad evidence {label}"
    let some (.recInfo recInfo) := checked.find? `Evidence.rec | throwError "missing evidence"
    IO.println s!"PARAM evidence {label} {recInfo.levelParams.length} {recInfo.k}"

-- 同じブロックのコンストラクタ名は、型の検査がすべて終わるまで見えない。
#eval show CoreM Unit from do
  let family := mkConst `Stage
  let erased := mkApp (mkLambda `x .default family (mkConst `Nat)) (mkConst `Stage.first)
  let cases := [Constructor.mk `Stage.first family, Constructor.mk `Stage.next (bindParam erased family)]
  let decl := Declaration.inductDecl [] 0 [⟨`Stage, mkSort (.succ .zero), cases⟩] false
  let env := (← getEnv).toKernelEnv
  IO.println s!"PARAM sibling {(env.addDeclCore 1000000 1000 decl none).isOk}"

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let n := mkConst ``Nat
  let u := mkSort .one
  let wrap := identityApp (mkSort (.succ .one))
  let result := mkApp (mkConst `Wrapped) (mkBVar 0)
  for (label, type, ret) in [("head", wrap (bindParam n u), result),
      ("tail", bindParam n (wrap u), result),
      ("ctor", bindParam n u, identityApp u result)] do
    for params in [0, 1] do
      let ctor := Constructor.mk `Wrapped.mk (bindParam n ret)
      let decl := Declaration.inductDecl [] params [⟨`Wrapped, type, [ctor]⟩] false
      IO.println s!"PARAM wrapped {label} {params} {(env.addDeclCore 1000000 1000 decl none).isOk}"

-- 簡約すると消える型引数も、宣言時点では共通パラメータに従う。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let u := mkSort .one
  let t := mkConst `Hidden
  let ignoreType := mkLambda `t .default u (mkConst ``Nat)
  for (label, arg) in [("same", mkBVar 0), ("other", mkConst ``Nat),
      ("beta", identityApp u (mkBVar 0))] do
    let field := mkApp ignoreType (mkApp t arg)
    let type := bindParam u (bindParam field (mkApp t (mkBVar 1)))
    let family := InductiveType.mk `Hidden (bindParam u u) [⟨`Hidden.mk, type⟩]
    for flag in [false, true] do
      let decl := Declaration.inductDecl [] 1 [family] flag
      IO.println s!"PARAM hidden {label} {flag} {(env.addDeclCore 1000000 1000 decl none).isOk}"

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let u := mkSort .one
  for (spelling, name) in [("_nested", `_nested), ("_nested.X", `_nested.X),
      ("_nestedX", `_nestedX), ("Outer._nested.X", `Outer._nested.X),
      ("«_nested».X", `«_nested».X), ("«_nested.X»", `«_nested.X»),
      ("_nested.3", Name.num `_nested 3), ("«_nested».«a.b»", `«_nested».«a.b»)] do
    let ax := Declaration.axiomDecl {name, levelParams := [], type := u, isUnsafe := false}
    let .ok base := env.addDeclCore 1000000 1000 ax none | throwError "bad axiom"
    let field := mkConst name
    let ctor := Constructor.mk `Guarded.mk (bindParam field (mkConst `Guarded))
    for (label, family) in [("header", InductiveType.mk `Guarded (bindParam field u) []),
        ("field", InductiveType.mk `Guarded u [ctor])] do
      let decl := Declaration.inductDecl [] 0 [family] false
      IO.println s!"PARAM reserved {spelling} {label} {(base.addDeclCore 1000000 1000 decl none).isOk}"

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let t := mkConst `BranchAt
  let n := mkConst ``Nat
  for (label, index) in [("fixed", mkRawNatLit 0), ("local", mkBVar 0)] do
    let children := mkApp (mkConst ``List [.zero]) (mkApp t index)
    let ctor := Constructor.mk `BranchAt.mk (bindParam n (bindParam children (mkApp t (mkBVar 1))))
    let family := InductiveType.mk `BranchAt (bindParam n (mkSort .one)) [ctor]
    let decl := Declaration.inductDecl [] 0 [family] false
    let result := env.addDeclCore 1000000 1000 decl none
    IO.println s!"PARAM nestedIndex {label} {result.isOk}"
    if let .error (.other msg) := result then
      IO.println s!"PARAM nestedError {label} {msg}"

-- 同時に複数の誤りがある場合も、最初の診断を照合する。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let n := mkConst ``Nat
  let type := mkSort .one
  let family := bindParam n type
  let bad := mkConst `Bad
  let other := mkConst `Other
  let single := fun (count : Nat) (header : Expr) (ctors : List Constructor) =>
    Declaration.inductDecl [] count [⟨`Bad, header, ctors⟩] false
  let wrong := fun body => Constructor.mk `Bad.mk (bindParam n body)
  let mutualBad := fun body => Declaration.inductDecl [] 1
    [⟨`Bad, family, [wrong body]⟩, ⟨`Other, family, []⟩] false
  let cases := [
    ("maxSmall", single (2^63-1) type []), ("large", single (2^63) type []),
    ("end", single 0 n []), ("endIndex", single 0 (bindParam n n) []),
    ("domain", single 1 family [⟨`Bad.mk, bindParam (mkConst ``Bool) n⟩]),
    ("unknownBeforeDomain", single 1 family [⟨`Bad.mk, bindParam (mkConst ``Bool) (mkConst `Absent)⟩]),
    ("levels", single 0 type [⟨`Bad.mk, mkConst `Bad [.zero]⟩]),
    ("missing", single 1 family [wrong bad]),
    ("firstField", mutualBad (bindParam bad other)),
    ("firstApp", mutualBad (mkApp bad other)),
    ("reserved", single 0 type [⟨`Bad.mk, mkConst `_nested.Hidden⟩])]
  for (label, decl) in cases do
    let result := match env.addDeclCore 1000000 1000 decl none with
      | .error (.other msg) => s!"other {msg}"
      | .error (.typeExpected ..) => "typeExpected"
      | .error (.unknownConstant ..) => "unknownConstant"
      | .error _ => "unexpected"
      | .ok _ => "accepted"
    IO.println s!"PARAM invalid {label} {result}"

-- 宇宙パラメータが重複しているとき、先に検出される誤りはどれか。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let family := fun header => [InductiveType.mk `ChoiceTest header []]
  let type := mkSort .one
  let cases := [
    ("empty", 0, []), ("missing", 1, family type),
    ("wrapped", 1, family (.mdata {} (bindParam type type))),
    ("valid", 1, family (bindParam type type)),
    ("unknown", 0, family (mkConst `Absent)),
    ("large", 2^63, family type),
    ("reserved", 0, family (mkConst `_nested.Hidden))]
  for (label, count, families) in cases do
    let decl := Declaration.inductDecl [`u, `u] count families false
    match env.addDeclCore 1000000 1000 decl none with
    | .error (.other msg) => IO.println s!"PARAM priority {label} {msg}"
    | _ => throwError "expected a kernel error for {label}"

-- 補助型を探す前処理は、型名・宇宙名・ヘッダの型検査よりも先に行われる。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let type := mkSort .one
  let n := mkConst ``Nat
  let header := bindParam type type
  let absent := bindParam type (mkConst `MissingHeader)
  let dup := [`u, `u]
  let self := mkConst `Early [.param `u, .param `u]
  let captured := mkApp (mkConst ``List [.zero]) (mkApp self (mkBVar 0))
  let cases := [
    ("duplicate", `Early, dup, 1, header, n),
    ("wrapped", `Early, dup, 1, header, Expr.mdata {} (bindParam type n)),
    ("unknown", `Early, [], 1, absent, n),
    ("occupied", ``Nat, [], 1, header, type),
    ("capture", `Early, dup, 0, bindParam n type, bindParam n (bindParam captured n)),
    ("complete", `Early, dup, 1, header, bindParam type n)]
  for (label, name, levels, count, sig, ctor) in cases do
    let decl := Declaration.inductDecl levels count [⟨name, sig, [⟨`Early.mk, ctor⟩]⟩] false
    let .error (.other msg) := env.addDeclCore 1000000 1000 decl none
      | throwError "unexpected result for {label}"
    IO.println s!"PARAM early {label} {msg}"

-- 登録失敗時の例外に含まれる環境と、呼び出し前の環境を区別する。
#eval show CoreM Unit from do
  let original := (← getEnv).toKernelEnv
  let names := [`SnapA, `SnapB, `SnapA.mk, `SnapB.mk, `SnapA.rec, `SnapB.rec]
  let family := fun (name ctor : Name) (ty : Expr) =>
    InductiveType.mk name (mkSort .one) [⟨ctor, ty⟩]
  let a := family `SnapA `SnapA.mk (mkConst `SnapA)
  let b := mkConst `SnapB
  let cases := [
    ("unknown", family `SnapB `SnapB.mk (mkConst `MissingSnap)),
    ("ctor", family `SnapB `SnapA.mk b),
    ("firstRec", family `SnapB `SnapA.rec b),
    ("lastRec", family `SnapB `SnapB.rec b)]
  for (label, second) in cases do
    let decl := Declaration.inductDecl [] 0 [a, second] false
    let .error err := original.addDeclCore 1000000 1000 decl none | throwError "accepted {label}"
    let (env, culprit) ← match err with
      | .alreadyDeclared e n | .unknownConstant e n => pure (e, n)
      | _ => throwError "unexpected exception for {label}"
    let kinds := names.map fun n => match env.find? n with
      | some (.inductInfo _) => "inductive"
      | some (.ctorInfo _) => "constructor"
      | some (.recInfo _) => "recursor"
      | none => "-"
      | _ => "other"
    IO.println s!"PARAM snapshot {label} {culprit} {String.intercalate " " kinds}"
    unless names.all (fun n => (original.find? n).isNone) do throwError "changed input"

-- 再帰引数の表示名と、生成された帰納法の仮定名を対で読む。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let t := mkConst `NameTree
  let names : List Name := [.anonymous, .str .anonymous "_", `child, `tree.child,
    .num `child 7, .num .anonymous 3, .str `tree "a.b", .str .anonymous "7",
    .str .anonymous "a b", .str .anonymous "x?", .str .anonymous "x!",
    .str (.str `tree "_@") "child", addMacroScope `Demo `child 42,
    addMacroScope `Demo (.num `child 7) 42, .str .anonymous "x._@.y",
    addMacroScope `Demo .anonymous 42, .str .anonymous "",
    addMacroScope `Demo (.str .anonymous "7") 42, addMacroScope `Demo (.num .anonymous 7) 42,
    addMacroScope `Demo (.str .anonymous "x.y") 42, addMacroScope `Demo `x.y 42,
    addMacroScope `Demo (.str .anonymous "«a.b»") 42, addMacroScope `Demo (.str .anonymous "") 42,
    addMacroScope `Demo (.str (.str `tree "_@") "child") 42,
    .str .anonymous "?a.b", .str (.str .anonymous "?a") "b"]
  for name in names do
    let field := mkForall name .implicit (mkApp (mkConst ``outParam [.one]) t) t
    let decl := Declaration.inductDecl [] 0 [⟨`NameTree, mkSort .one, [⟨`NameTree.node, field⟩]⟩] false
    let .ok child := env.addDeclCore 1000000 10000 decl none | throwError "failed {name}"
    let some (.recInfo info) := child.find? `NameTree.rec | throwError "missing recursor"
    let minor := info.type.bindingBody!.bindingDomain!
    let ih := minor.bindingBody!
    IO.println s!"PARAM ih {exportName minor.bindingName!} => {exportName ih.bindingName!} {minor.binderInfo.isImplicit} {ih.binderInfo.isImplicit} {minor.bindingDomain! == t}"

inductive ProbeLargeBox (α : Type) : Type 1 where
  | mk

#eval show CoreM Unit from do
  let tree := mkConst `SmallTree
  let domain := mkApp (mkConst ``ProbeLargeBox) tree
  let ctor := Constructor.mk `SmallTree.mk (bindParam domain tree)
  let decl := Declaration.inductDecl [] 0 [⟨`SmallTree, mkSort .one, [ctor]⟩] false
  let .error (.other msg) := (← getEnv).addDeclCore 1000000 10000 decl none
    | throwError "expected universe mismatch"
  IO.println s!"PARAM indexBox mismatch {msg}"

def ProbeIndexAlias := Nat → Type

-- 共通引数の後ろにある添字の Π と結果の Sort が簡約で現れる場合。
#eval show CoreM Unit from do
  let env ← getEnv
  let type := mkSort .one
  let higher := mkSort (.succ .one)
  let n := mkConst ``Nat
  let index := bindParam n type
  let zero := mkRawNatLit 0
  let box := mkConst `IndexBox
  let tree := mkConst `IndexTree
  let intro := bindParam type (bindParam (mkBVar 0) (mkApp2 box (mkBVar 1) zero))
  let branch := bindParam (mkApp2 box tree zero) tree
  for (label, tail) in [("plain", index), ("alias", mkConst ``ProbeIndexAlias),
      ("beta", identityApp higher index), ("tag", Expr.mdata {} index),
      ("let", mkLet `t higher index (mkBVar 0)), ("result", bindParam n (identityApp higher type))] do
    let container := Declaration.inductDecl [] 1
      [⟨`IndexBox, bindParam type tail, [⟨`IndexBox.mk, intro⟩]⟩] false
    let .ok base := env.addDeclCore 1000000 10000 container none | throwError "container {label}"
    let decl := Declaration.inductDecl [] 0
      [⟨`IndexTree, type, [⟨`IndexTree.leaf, tree⟩, ⟨`IndexTree.mk, branch⟩]⟩] false
    let .ok child := base.addDeclCore 1000000 10000 decl none | throwError "tree {label}"
    let some (.recInfo aux) := child.toKernelEnv.find? `IndexTree.rec_1 | throwError "missing recursor"
    let fn := fun domain body => mkLambda `x .default domain body
    let boxed := mkApp2 box tree zero
    let motive := fn n (fn (mkApp2 box tree (mkBVar 0)) n)
    let pass := fun domain => fn domain (fn n (mkBVar 0))
    let value := mkApp (mkConst `IndexTree.mk) (mkApp2 (mkConst `IndexBox.mk) tree (mkConst `IndexTree.leaf))
    let call := mkAppN (mkConst `IndexTree.rec [.one])
      #[fn tree n, motive, mkRawNatLit 7, pass boxed, pass tree, value]
    let .ok inferred := Kernel.check child {} call | throwError "ill-typed call {label}"
    let typed := (Kernel.isDefEq child {} inferred n).toOption == some true
    let reduced := (Kernel.whnf child {} call).toOption == some (mkRawNatLit 7)
    IO.println s!"PARAM indexBox {label} {aux.numIndices} {aux.numMotives} {aux.numMinors} {typed} {reduced}"

inductive ProbePhantom (α : Type) where
  | mk

inductive ProbeBox (α : Type) where
  | mk (value : α)

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let tree := mkConst `QueueTree
  let list := mkApp (mkConst ``List [.zero])
  let box := mkApp (mkConst ``ProbeBox)
  let phantom := mkApp (mkConst ``ProbePhantom)
  let reserved := Declaration.axiomDecl ⟨⟨`QueueTree.rec_2, [], mkSort .one⟩, false⟩
  let .ok occupied := env.addDeclCore 1000000 10000 reserved none | throwError "cannot reserve name"
  for (label, fields) in [("unused", [phantom (list tree)]),
                          ("used", [box (list tree)]),
                          ("siblings", [box (list tree), phantom tree]),
                          ("shared", [box (list tree), list tree])] do
    let ctor := Constructor.mk `QueueTree.mk (fields.foldr bindParam tree)
    let decl := Declaration.inductDecl [] 0 [⟨`QueueTree, mkSort .one, [ctor]⟩] false
    let .ok child := env.addDeclCore 1000000 10000 decl none | throwError "failed {label}"
    let some (.inductInfo info) := child.find? `QueueTree | throwError "missing family"
    let some (.recInfo main) := child.find? `QueueTree.rec | throwError "missing recursor"
    let mut order := []
    for name in [`QueueTree.rec_1, `QueueTree.rec_2, `QueueTree.rec_3] do
      if let some (.recInfo aux) := child.find? name then
        order := order ++ aux.rules.map (fun r => toString r.ctor)
    IO.println s!"PARAM queue {label} {info.numNested} {main.numMotives} {main.numMinors} {String.intercalate " " order}"
    let result := match occupied.addDeclCore 1000000 10000 decl none with
      | .ok _ => "ok"
      | .error (.alreadyDeclared e n) =>
        let names := [`QueueTree, `QueueTree.mk, `QueueTree.rec, `QueueTree.rec_1,
                      `QueueTree.rec_2, `QueueTree.rec_3, `_nested.ProbeBox_1, `_nested.ProbeBox_1.mk,
                      `_nested.List_2, `_nested.List_2.rec, `_nested.ProbePhantom_2, `_nested.List_3.rec]
        let kinds := names.map fun name => match e.find? name with
          | some (.inductInfo _) => "inductive"
          | some (.ctorInfo _) => "constructor"
          | some (.recInfo _) => "recursor"
          | some (.axiomInfo _) => "axiom"
          | none => "-"
          | _ => "other"
        s!"{n} {String.intercalate " " kinds}"
      | _ => "unexpected"
    IO.println s!"PARAM occupied {label} {result}"

-- 二つの List に対して同じ補助再帰子を使えるか。
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let tree := mkConst `BranchTree
  let n := mkConst ``Nat
  let list := mkApp (mkConst ``List [.zero])
  let first := mkForall `i .default n tree
  let beta := identityApp (mkSort .one) tree
  for (label, second) in [("same", first), ("rename", mkForall `j .default n tree),
      ("implicit", mkForall `i .implicit n tree), ("beta", bindParam n beta),
      ("different", bindParam (mkConst ``Bool) tree)] do
    let ctor := Constructor.mk `BranchTree.mk (bindParam (list first) (bindParam (list second) tree))
    let decl := Declaration.inductDecl [] 0 [⟨`BranchTree, mkSort .one, [ctor]⟩] false
    let .ok child := env.addDeclCore 1000000 10000 decl none | throwError "failed {label}"
    let some (.inductInfo info) := child.find? `BranchTree | throwError "missing family"
    let some (.recInfo recInfo) := child.find? `BranchTree.rec | throwError "missing recursor"
    let extra := (child.find? `BranchTree.rec_2).isSome
    let mut body := recInfo.type
    for _ in [:recInfo.numMotives] do
      body := body.bindingBody!
    let some ctorInfo := child.find? `BranchTree.mk | throwError "missing constructor"
    let describe := fun (sig : Expr) =>
      let elem := sig.bindingBody!.bindingDomain!.appArg!
      s!"{elem.bindingName!}/{elem.binderInfo.isImplicit}"
    IO.println s!"PARAM containers {label} {info.numNested} {recInfo.numMotives} {recInfo.numMinors} {extra} {describe ctorInfo.type} {describe body.bindingDomain!}"
