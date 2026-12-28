-- 一つの宣言の中で、同じ部分式は一度だけ記録する。
-- 子を先に登録するので、参照先は常に今の行より前にある。
private structure TermTable where
  ids : Std.HashMap Expr Nat := {}
  nodes : Array Json := #[]

private partial def internTerm (e : Expr) : StateM TermTable Json := do
  if let some i := (← get).ids[e]? then return node "ref" [toJson i]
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
