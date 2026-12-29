-- 一つの宣言の中で、同じ部分式は一度だけ記録する。
-- 子を先に登録するので、参照先は常に今の行より前にある。
private structure TermTable where
  -- 通常の Expr の比較では、束縛名や暗黙指定だけが違う項が一つにまとまる。
  ids : ExprStructMap Nat := {}
  -- 宇宙変数を含む式は構造だけでまとめない。参照元を保持し、アドレスの再利用を防ぐ。
  exprIds : Std.HashMap USize (Expr × Nat) := {}
  paramIds : Std.HashMap USize (Level × Nat) := {}
  nodes : Array Json := #[]

-- アドレスは表の検索にだけ使う。出力には宣言内で最初に出現した順の番号を載せる。
private unsafe def internLevel (l : Level) : StateM TermTable Json := do
  if !l.hasParam then return encodeLevel l
  match l with
  | .param n =>
    let key := ptrAddrUnsafe l
    let ids := (← get).paramIds
    let i := (ids[key]?.map Prod.snd).getD ids.size
    if i == ids.size then modify fun t => { t with paramIds := ids.insert key (l, i) }
    return node "param" [toJson (exportName n), toJson i]
  | .succ a => return node "succ" [← internLevel a]
  | .max a b => return node "max" [← internLevel a, ← internLevel b]
  | .imax a b => return node "imax" [← internLevel a, ← internLevel b]
  | _ => return encodeLevel l

private unsafe def internTerm (e : Expr) : StateM TermTable Json := do
  if e.hasLevelParam then
    if let some (_, i) := (← get).exprIds[ptrAddrUnsafe e]? then return node "ref" [toJson i]
  else if let some i := (← get).ids[ExprStructEq.mk e]? then return node "ref" [toJson i]
  let row ← match e with
    | .sort l => pure (node "sort" [← internLevel l])
    | .const n ls => pure (node "const" [toJson (exportName n), toJson (← ls.mapM internLevel)])
    | .app f a => pure (node "app" [← internTerm f, ← internTerm a])
    | .lam n a b i => pure (node "lam" [← internTerm a, ← internTerm b, toJson (exportName n), encodeBinder i])
    | .forallE n a b i => pure (node "pi" [← internTerm a, ← internTerm b, toJson (exportName n), encodeBinder i])
    | .letE n a v b d => pure (encodeLet n (← internTerm a) (← internTerm v) (← internTerm b) d)
    | .proj n i x => pure (node "proj" [toJson (exportName n), toJson i, ← internTerm x])
    | .mdata data x => pure (node "mdata" [ReplayMetadata.encode data, ← internTerm x])
    | _ => pure (encodeTerm e)
  let i := (← get).nodes.size
  modify fun t =>
    let t := { t with nodes := t.nodes.push row }
    if e.hasLevelParam then { t with exprIds := t.exprIds.insert (ptrAddrUnsafe e) (e, i) }
    else { t with ids := t.ids.insert e i }
  return node "ref" [toJson i]

-- 同じ式だけを共有し、表示名と暗黙指定は別々に復元できることを確かめる。
private unsafe def checkBinderSharing : StateM TermTable Bool := do
  let fn := fun name info => mkLambda name info (mkSort .one) (mkBVar 0)
  let x ← internTerm (fn `x .default)
  let y ← internTerm (fn `y .default)
  let implicitX ← internTerm (fn `x .implicit)
  let again ← internTerm (fn `x .default)
  let localTerm := fun flag => mkLet `x (mkConst ``Nat) (mkRawNatLit 0) (mkBVar 0) flag
  let ordinary ← internTerm (localTerm false)
  let nondep ← internTerm (localTerm true)
  return x != y && x != implicitX && y != implicitX && x == again && ordinary != nondep

#eval show IO Unit from do
  unless (checkBinderSharing.run {}).1 do throw <| IO.userError "binder sharing"

private unsafe def checkMetadataSharing : StateM TermTable Bool := do
  let n := mkConst ``Nat
  let plain ← internTerm n
  let tagged ← internTerm (.mdata ⟨[(`borrowed, .ofBool true)]⟩ n)
  let other ← internTerm (.mdata ⟨[(`borrowed, .ofBool false)]⟩ n)
  return plain != tagged && tagged != other

#eval show IO Unit from do
  unless (checkMetadataSharing.run {}).1 do throw <| IO.userError "metadata sharing"
