-- 一つの宣言の中で、同じ部分式は一度だけ記録する。
-- 子を先に登録するので、参照先は常に今の行より前にある。
private structure TermTable where
  -- 通常の Expr の比較では、束縛名や暗黙指定だけが違う項が一つにまとまる。
  ids : ExprStructMap Nat := {}
  nodes : Array Json := #[]

private partial def internTerm (e : Expr) : StateM TermTable Json := do
  if let some i := (← get).ids[ExprStructEq.mk e]? then return node "ref" [toJson i]
  let row ← match e with
    | .app f a => pure (node "app" [← internTerm f, ← internTerm a])
    | .lam n a b i => pure (node "lam" [← internTerm a, ← internTerm b, toJson n.toString, encodeBinder i])
    | .forallE n a b i => pure (node "pi" [← internTerm a, ← internTerm b, toJson n.toString, encodeBinder i])
    | .letE n a v b _ => pure (node "let" [← internTerm a, ← internTerm v, ← internTerm b, toJson n.toString])
    | .proj n i x => pure (node "proj" [toJson n.toString, toJson i, ← internTerm x])
    | .mdata _ x => return ← internTerm x
    | _ => pure (encodeTerm e)
  let i := (← get).nodes.size
  modify fun t => { ids := t.ids.insert e i, nodes := t.nodes.push row }
  return node "ref" [toJson i]

-- 同じ式だけを共有し、表示名と暗黙指定は別々に復元できることを確かめる。
private def checkBinderSharing : StateM TermTable Bool := do
  let fn := fun name info => mkLambda name info (mkSort .one) (mkBVar 0)
  let x ← internTerm (fn `x .default)
  let y ← internTerm (fn `y .default)
  let implicitX ← internTerm (fn `x .implicit)
  let again ← internTerm (fn `x .default)
  return x != y && x != implicitX && y != implicitX && x == again

#guard (checkBinderSharing.run {}).1
