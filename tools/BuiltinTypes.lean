import Lean.CoreM
open Lean

deriving instance ToJson, FromJson for Name, String.Pos.Raw, Substring.Raw,
  Syntax.Preresolved, SourceInfo, Syntax, DataValue

private def encLevel : Level → Json
  | .zero => toJson (0 : Nat)
  | .succ u => Json.arr #[toJson "succ", encLevel u]
  | .max u v => Json.arr #[toJson "max", encLevel u, encLevel v]
  | .imax u v => Json.arr #[toJson "imax", encLevel u, encLevel v]
  | .param n => Json.arr #[toJson "param", toJson n.toString]
  | .mvar id => Json.arr #[toJson "levelMVar", toJson id.name.toString]

private def encBinder : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private partial def encExpr : Expr → Json
  | .bvar i => Json.arr #[toJson "var", toJson i]
  | .sort u => Json.arr #[toJson "sort", encLevel u]
  | .const n us => Json.arr #[toJson "const", toJson n.toString, toJson (us.map encLevel)]
  | .app f x => Json.arr #[toJson "app", encExpr f, encExpr x]
  | .lam n d b i => Json.arr #[toJson "lam", encExpr d, encExpr b, toJson n.toString, encBinder i]
  | .forallE n d b i => Json.arr #[toJson "pi", encExpr d, encExpr b, toJson n.toString, encBinder i]
  | .letE n t v b _ => Json.arr #[toJson "let", encExpr t, encExpr v, encExpr b, toJson n.toString]
  | .lit (.natVal n) => Json.arr #[toJson "nat", toJson n]
  | .lit (.strVal s) => Json.arr #[toJson "str", toJson s]
  | .proj n i e => Json.arr #[toJson "proj", toJson n.toString, toJson i, encExpr e]
  | .mdata data e => Json.arr #[toJson "mdata", toJson data.entries, encExpr e]
  | .mvar id => Json.arr #[toJson "mvar", toJson id.name.toString]
  | .fvar id => Json.arr #[toJson "fvar", toJson id.name.toString]

#eval show CoreM Unit from do
  let names := [``Nat, ``Nat.zero, ``Nat.succ, ``Nat.add, ``Eq, ``Eq.refl,
    ``List, ``List.nil, ``List.cons, ``Subtype, ``Subtype.mk, ``Quot, ``Quot.mk,
    ``Bool, ``Bool.false, ``Bool.true, ``String, ``String.ofList, ``Char.ofNat]
  for name in names do
    let info ← getConstInfo name
    let kind := match info with
      | .defnInfo _ => "definition"
      | .axiomInfo _ => "axiom"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    let hint := match info with
      | .defnInfo d => match d.hints with
        | .abbrev => "abbrev"
        | .opaque => "opaque"
        | .regular h => s!"regular:{h.toNat}"
      | _ => "none"
    let body := match info.value? true with
      | some value => encExpr value
      | none => Json.null
    if [``Nat.add, ``String.ofList, ``Char.ofNat].contains name then
      let deps := match info.value? true with
        | some value => value.getUsedConstants.toList.map fun (n : Name) => n.toString
        | none => []
      IO.println s!"BUILTIN_DEPS {name} {String.intercalate "," deps}"
    let row := Json.arr #[toJson name.toString, toJson (info.levelParams.map fun n => n.toString),
      encExpr info.type, toJson kind, toJson info.isUnsafe, toJson info.isPartial, toJson hint, body]
    IO.println s!"BUILTIN {row.compress}"
