open Lean

private def node (tag : String) (xs : List Json) : Json :=
  Json.arr ((toJson tag :: xs).toArray)

private partial def encodeTerm : Expr → Json
  | .bvar i => node "var" [toJson i]
  | .sort l => node "sort" [toJson l.toNat]
  | .const n ls => node "const" [toJson n.toString, toJson (ls.map Level.toNat)]
  | .app f a => node "app" [encodeTerm f, encodeTerm a]
  | .lam _ a b _ => node "lam" [encodeTerm a, encodeTerm b]
  | .forallE _ a b _ => node "pi" [encodeTerm a, encodeTerm b]
  | .letE _ a v b _ => node "let" [encodeTerm a, encodeTerm v, encodeTerm b]
  | .lit (.natVal n) => node "nat" [toJson n]
  | .lit (.strVal s) => node "str" [toJson s]
  | .proj n i e => node "proj" [toJson n.toString, toJson i, encodeTerm e]
  | .mdata _ e => encodeTerm e
  | _ => Json.null

private def dumpDecl (name : Name) (u : Nat) : CoreM Unit := do
  let info ← getConstInfo name
  let levels := info.levelParams.map fun _ ↦ Level.ofNat u
  let encode := fun e ↦ encodeTerm (Expr.instantiateLevelParams e info.levelParams levels)
  let row := Json.arr #[toJson name.toString, encode info.type, toJson ((info.value? true).map encode)]
  IO.println ("EXPORT " ++ row.compress)
