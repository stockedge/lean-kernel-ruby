-- 注釈の名前は表示用の文字列にせず、数値と文字列の区別を残す。
namespace ReplayMetadata
deriving instance ToJson, FromJson for Name, String.Pos.Raw, Substring.Raw,
  Syntax.Preresolved, SourceInfo, Syntax, DataValue

def encode (data : MData) : Json := toJson data.entries

def decode (json : Json) : Except String MData := do
  return ⟨← fromJson? json⟩

private def roundTrip : Bool := Id.run do
  let name := Name.num (.str .anonymous "a.b") 42
  let syntaxValue := Syntax.node (.synthetic ⟨1⟩ ⟨4⟩ true) name #[mkIdent name, .atom .none "茶"]
  let data : MData := ⟨[
    (`tag, .ofString "ref"), (`tag, .ofBool false), (name, .ofName name),
    (`count, .ofNat (2^80)), (`offset, .ofInt (-3)), (`tree, .ofSyntax syntaxValue)]⟩
  let .ok json := Json.parse (encode data).compress | return false
  let .ok restored := decode json | return false
  return restored.entries == data.entries && encode restored == encode data

#guard roundTrip
end ReplayMetadata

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
    | .letE n a v b d => pure (encodeLet n (← internTerm a) (← internTerm v) (← internTerm b) d)
    | .proj n i x => pure (node "proj" [toJson n.toString, toJson i, ← internTerm x])
    | .mdata data x => pure (node "mdata" [ReplayMetadata.encode data, ← internTerm x])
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
  let localTerm := fun flag => mkLet `x (mkConst ``Nat) (mkRawNatLit 0) (mkBVar 0) flag
  let ordinary ← internTerm (localTerm false)
  let nondep ← internTerm (localTerm true)
  return x != y && x != implicitX && y != implicitX && x == again && ordinary != nondep

#guard (checkBinderSharing.run {}).1

private def checkMetadataSharing : StateM TermTable Bool := do
  let n := mkConst ``Nat
  let plain ← internTerm n
  let tagged ← internTerm (.mdata ⟨[(`borrowed, .ofBool true)]⟩ n)
  let other ← internTerm (.mdata ⟨[(`borrowed, .ofBool false)]⟩ n)
  return plain != tagged && tagged != other

#guard (checkMetadataSharing.run {}).1
