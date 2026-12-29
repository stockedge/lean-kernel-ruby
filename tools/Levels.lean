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
