-- PROPSORT
#eval show IO Unit from do
  let empty ← mkEmptyEnvironment
  let u := Level.param `u
  let cases : List (String × Level) := [
    ("zero", .zero), ("positive", .succ .zero), ("unknown", u),
    ("imaxZero", .imax u .zero), ("maxZero", .max (.imax u .zero) .zero),
    ("unknownRight", .imax .zero u), ("maxUnknown", .max u (.imax u .zero))]
  for (label, level) in cases do
    let ax := fun n t => Declaration.axiomDecl ⟨⟨n, [`u], t⟩, false⟩
    let prop := mkConst `P [u]
    let mut env := empty
    for decl in [ax `P (mkSort level), ax `p prop, ax `q prop] do
      let .ok next := env.addDeclCore 0 1000 decl none | throw <| IO.userError label
      env := next
    let .ok equal := Kernel.isDefEq env {} (mkConst `p [u]) (mkConst `q [u])
      | throw <| IO.userError label
    let thm := Declaration.thmDecl {
      name := `t, levelParams := [`u], type := prop, value := mkConst `p [u] }
    let accepted ← match env.addDeclCore 0 1000 thm none with
      | .ok _ => pure true
      | .error (.thmTypeIsNotProp ..) => pure false
      | _ => throw <| IO.userError label
    IO.println s!"PROPSORT {label} {equal} {accepted}"

@[noinline] private def freshLevelParam (n : Name) : Level := .param n

-- 同じ照会内で、引数型を調べた結果が本体でも使われるかを確認する。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let u := Level.param `u
  let other := freshLevelParam `u
  let raw := mkSort (.max u .zero)
  let decl := Declaration.axiomDecl ⟨⟨`CachedSort, [`u, `v], raw⟩, false⟩
  let .ok base := env.addDeclCore 0 10000 decl none | throw <| IO.userError "CachedSort"
  for (label, x, y) in [("same", u, other), ("nested", .succ u, .succ other),
      ("distinct", u, .param `w), ("equivalent", u, .max u .zero)] do
    for (a,b) in [(u,other),(other,u)] do
      let term := mkLambda `x .default (mkConst `CachedSort [a,x]) (mkConst `CachedSort [b,y])
      let .ok (.forallE _ _ result _) := Kernel.check base {} term | throw <| IO.userError "check"
      IO.println s!"LEVELCACHE {label} {result == raw} {result == mkSort u}"

-- 同名の二つの節をまとめた後、どちらが残ったかを次の代入で観察する。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let u := Level.param `u
  let other := freshLevelParam `u
  let raw := mkSort (.max u .zero)
  let wrap := Declaration.axiomDecl ⟨⟨`Wrap, [`u], raw⟩, false⟩
  let .ok base := env.addDeclCore 0 10000 wrap none | throw <| IO.userError "Wrap"
  let a := Level.param `a
  let b := Level.param `b
  for (label, op) in [("max", Level.max a b), ("imax", Level.imax a b)] do
    let merge := Declaration.axiomDecl ⟨⟨`Merge, [`a, `b], mkSort op⟩, false⟩
    let .ok child := base.addDeclCore 0 10000 merge none | throw <| IO.userError "Merge"
    for args in [[u, other], [other, u], [u, u], [other, other]] do
      let .ok (.sort chosen) := Kernel.check child {} (mkConst `Merge args)
        | throw <| IO.userError "select"
      let .ok result := Kernel.check child {} (mkConst `Wrap [chosen])
        | throw <| IO.userError "check"
      IO.println s!"MERGE {label} {result == raw} {result == mkSort u}"

-- 同じパラメータを再利用した枝と、別のパラメータを代入した枝の構文を比較する。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let u := Level.param `u
  let v := Level.param `v
  let raw := Level.max u .zero
  let decl := Declaration.axiomDecl {
    name := `RawLevel, levelParams := [`u, `v], type := mkSort (.imax raw v), isUnsafe := false }
  let .ok base := env.addDeclCore 0 10000 decl none | throw <| IO.userError "RawLevel"
  for (a, b) in [(u, v), (u, .param `w), (.param `w, v), (.one, .zero),
                 (freshLevelParam `u, freshLevelParam `v)] do
    let .ok ty := Kernel.check base {} (mkConst `RawLevel [a, b])
      | throw <| IO.userError "RawLevel check"
    IO.println s!"SUBST {ty == mkSort (.imax raw b)} {ty == mkSort (.imax a b)} {ty == mkSort .zero}"

-- 同じ宣言の中に、同名で別々に作った二つの宇宙変数を置く。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let u := Level.param `u
  let other := freshLevelParam `u
  let raw := fun x => mkSort (.max x .zero)
  let arrow := fun a b => mkForall `x .default a b
  let type := arrow (raw u) (raw other)
  let (typeRef, table) := (internTerm type).run {}
  let (args, table) := ([u, other, .one].mapM internLevel).run table
  IO.println ("NODETABLE " ++ (Json.arr #[typeRef, .arr table.nodes, toJson args]).compress)
  let d := Declaration.axiomDecl {
    name := `TwoNodes, levelParams := [`u], type, isUnsafe := false }
  let .ok base := env.addDeclCore 0 10000 d none | throw <| IO.userError "TwoNodes"
  for arg in [u, other, .one] do
    let .ok (.forallE _ a b _) := Kernel.check base {} (mkConst `TwoNodes [arg])
      | throw <| IO.userError "TwoNodes check"
    IO.println s!"NODES {a == raw arg} {b == raw arg} {a == mkSort arg} {b == mkSort arg}"

-- 抽象的な宇宙レベルのまま比較する。具体的な自然数には代入しない。
-- フィールドの宇宙が許されるかは、実際の帰納型宣言で調べる。
private def acceptsField (env : Kernel.Environment) (a b : Level) : Bool := Id.run do
  let bind := fun d t => mkForall `x .default d t
  let params := [`u, `v, `w]
  let family := bind (mkSort a) (mkSort b)
  let result := mkApp (mkConst `Box (params.map Level.param)) (mkBVar 1)
  let intro := bind (mkSort a) (bind (mkBVar 0) result)
  let decl := Declaration.inductDecl params 1 [⟨`Box, family, [⟨`Box.mk, intro⟩]⟩] false
  return (env.addDeclCore 1000000 1000 decl none).isOk

-- 表示名の辞書順と Name の順序が異なる例を含め、正規化後の並びを調べる。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let names : List Name := [
    .anonymous, `a, `z, `a.a, `z.a, `a.z, .num `a 2, .num `a 10,
    .num `z 1, .num .anonymous 3, .str `a "2", .str .anonymous "a.b",
    .str .anonymous "", .str .anonymous "λ", .str (.num `z 1) "tail",
    .num `a.b 12, .num (.num `z 10) 3, .str `a "a b", .str `z "a.b",
    .str .anonymous "«a.b»", .str .anonymous "~#«a.b%BB", .str `z "a.b»",
    .str .anonymous "»", .str .anonymous "«2»", .str .anonymous "2"]
  for kind in ["param", "mvar"] do
    let level := fun n => if kind == "param" then Level.param n else Level.mvar ⟨n⟩
    for a in names do
      let mut row := ""
      let mut kernelRow := ""
      for b in names do
        let pair := Level.max (level a) (level b)
        row := row.push (if pair.normalize == pair then '1' else '0')
        let x := Level.succ (level a)
        let y := Level.succ (level b)
        let .ok same := Kernel.isDefEq env {} (mkSort (.max x y)) (mkSort (.imax x y))
          | throw <| IO.userError "kernel level comparison failed"
        kernelRow := kernelRow.push (if same then '1' else '0')
      IO.println s!"NAMEORDER {kind} {row} {exportName a}"
      IO.println s!"KERNELORDER {kind} {kernelRow} {exportName a}"

-- 型の比較が宣言の登録結果にも反映されることを確認する。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  for (a,b) in [(`z, `a.a), (`a.a, `z), (`z, `a), (`a, `z)] do
    let x := Level.succ (.param a)
    let y := Level.succ (.param b)
    let ax := Declaration.axiomDecl ⟨⟨`Source, [a,b], mkSort (.max x y)⟩, false⟩
    let .ok base := env.addDeclCore 0 10000 ax none | throw <| IO.userError "Source"
    let decl := Declaration.defnDecl {
      name := `Target, levelParams := [a,b], type := mkSort (.imax x y)
      value := mkConst `Source [.param a, .param b], hints := .regular 1, safety := .safe }
    let result := match base.addDeclCore 0 10000 decl none with
      | .ok _ => "ok"
      | .error (.declTypeMismatch ..) => "mismatch"
      | .error _ => "unexpected"
    IO.println s!"ORDERDECL {a} {b} {result}"

-- 表示が同じ二つの公理を環境に登録し、その参照と宇宙パラメータを送る。
#eval show CoreM Unit from do
  let a := Name.str .anonymous "a.b"
  let b := Name.str .anonymous "«a.b»"
  unless a.toString == b.toString do throwError "expected a display collision"
  let ax := fun name => Declaration.axiomDecl { name, levelParams := [], type := mkSort .one, isUnsafe := false }
  let env ← ofExceptKernelException ((← getEnv).addDeclCore 100000 1000 (ax a) none)
  let env ← ofExceptKernelException (env.addDeclCore 100000 1000 (ax b) none)
  let same ← ofExceptKernelException (Kernel.isDefEq env {} (mkConst a) (mkConst b))
  let row := Json.arr #[toJson ([a, b].map exportName), encodeTerm (mkConst a), encodeTerm (mkConst b),
    encodeTerm (mkSort (.max (.param a) (.param b))), toJson same]
  IO.println ("COLLISION " ++ row.compress)

#eval show CoreM Unit from do
  let mut level := Level.param `u
  for _ in [:2048] do level := .succ level
  let t := (mkSort level).instantiateLevelParams [`u] [.one]
  IO.println s!"DEEP {t == mkSort (Level.ofNat 2049)}"
  let domain := mkSort (.param `u)
  let mut scheme := domain
  let mut expected := mkSort .one
  for _ in [:2048] do
    scheme := mkForall `x .default domain scheme
    expected := mkForall `x .default (mkSort .one) expected
  IO.println s!"SCHEME {scheme.instantiateLevelParams [`u] [.one] == expected}"
  let mut nested := Level.param `v
  for _ in [:2048] do nested := .imax (.param `u) nested
  IO.println s!"IMAX {nested.normalize == nested}"
  let mut other := Level.param `w
  for _ in [:2048] do other := .imax (.param `u) other
  let candidates := Level.max other (.max nested (.succ nested))
  IO.println s!"ORDER {candidates.normalize == .max (.succ nested) other}"
  let bare := (← mkEmptyEnvironment).toKernelEnv
  let fits := acceptsField bare (.param `v) nested
  let fails := acceptsField bare (.param `u) nested
  IO.println s!"BOUND {fits} {fails}"

set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let u := Level.param `u
  let v := Level.param `v
  let w := Level.param `w
  -- 同名のパラメータとメタ変数、異なるメタ変数を区別する。
  let hole := Level.mvar ⟨`u⟩
  let other := Level.mvar ⟨`v⟩
  let atoms := [Level.zero, .succ .zero, .succ (.succ .zero), u, v, w, .succ u, .imax u v, .max u v,
                hole, other, .succ hole, .imax hole u, .max u hole]
  let mut levels := atoms.toArray
  for a in atoms do
    for b in atoms do
      levels := levels.push (.max a b) |>.push (.imax a b)
  for x in [Level.imax u (.max v w), .max (.imax u v) (.imax u w),
            .imax u (.imax v w), .imax (.max u v) w, .succ (.max u v),
            .max (.succ u) (.succ v), .succ (.imax u v)] do
    levels := levels.push x
  let env ← getEnv
  let bare := (← mkEmptyEnvironment).toKernelEnv
  for a in levels do
    let mut row := ""
    for b in levels do
      let eq ← ofExceptKernelException (Kernel.isDefEq env {} (mkSort a) (mkSort b))
      row := row.push (if eq then '1' else '0')
      row := row.push (if acceptsField bare a b then '1' else '0')
    IO.println s!"LEVEL {(encodeLevel a).compress} {row}"
