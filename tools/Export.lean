open Lean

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

-- Name.toString は文字列自体に » があると引用を省く。
-- 親子の区切りを保ったまま、この成分と予約済みの接頭辞だけを保護する。
private def protectName : Name → Name
  | .anonymous => .anonymous
  | .num parent i => .num (protectName parent) i
  | .str parent part =>
    let text := if part.contains '»' || part.startsWith "~#" then
      "~#" ++ ((part.replace "%" "%25").replace "»" "%BB")
    else part
    .str (protectName parent) text

private def exportName (name : Name) : String :=
  -- 通常の表示はマクロスコープ付きの名前や ? で始まる名前の引用を省略する。
  -- 成分ごとに引用し、既存の出力との互換性のためスコープの印だけ元に戻す。
  let text := Name.toStringWithSep "." true (protectName name)
  if name.hasMacroScopes then text.replace "«_@»" "_@" else text

#guard exportName (.str .anonymous "a.b") == "«a.b»"
#guard exportName (.str .anonymous "«a.b»") == "«~#«a.b%BB»"
#guard exportName (.str .anonymous "~#«a.b%BB") == "«~#~#«a.b%25BB»"
#guard exportName (addMacroScope `Demo (.str .anonymous "7") 42) == "«7»._@.Demo._hyg.42"
#guard exportName (addMacroScope `Demo (.num .anonymous 7) 42) == "7._@.Demo._hyg.42"
#guard exportName (.str .anonymous "?a.b") != exportName (.str (.str .anonymous "?a") "b")

private def node (tag : String) (xs : List Json) : Json :=
  Json.arr ((toJson tag :: xs).toArray)

private partial def encodeLevel (l : Level) : Json :=
  if l.isExplicit then toJson l.toNat
  else match l with
    | .param n => node "param" [toJson (exportName n)]
    | .mvar id => node "levelMVar" [toJson (exportName id.name)]
    | .succ a => node "succ" [encodeLevel a]
    | .max a b => node "max" [encodeLevel a, encodeLevel b]
    | .imax a b => node "imax" [encodeLevel a, encodeLevel b]
    | _ => Json.null

private def encodeBinder : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private def encodeLet (n : Name) (a v b : Json) (nondep : Bool) : Json :=
  node "let" ([a, v, b, toJson (exportName n)] ++ if nondep then [toJson true] else [])

private partial def encodeTerm : Expr → Json
  | .bvar i => node "var" [toJson i]
  | .mvar id => node "mvar" [toJson (exportName id.name)]
  | .fvar id => node "fvar" [toJson (exportName id.name)]
  | .sort l => node "sort" [encodeLevel l]
  | .const n ls => node "const" [toJson (exportName n), toJson (ls.map encodeLevel)]
  | .app f a => node "app" [encodeTerm f, encodeTerm a]
  | .lam n a b i => node "lam" [encodeTerm a, encodeTerm b, toJson (exportName n), encodeBinder i]
  | .forallE n a b i => node "pi" [encodeTerm a, encodeTerm b, toJson (exportName n), encodeBinder i]
  | .letE n a v b d => encodeLet n (encodeTerm a) (encodeTerm v) (encodeTerm b) d
  | .lit (.natVal n) => node "nat" [toJson n]
  | .lit (.strVal s) => node "str" [toJson s]
  | .proj n i e => node "proj" [toJson (exportName n), toJson i, encodeTerm e]
  | .mdata data e => node "mdata" [ReplayMetadata.encode data, encodeTerm e]

private def dumpDecl (name : Name) (u : Nat) : CoreM Unit := do
  let info ← getConstInfo name
  let levels := info.levelParams.map fun _ ↦ Level.ofNat u
  let encode := fun e ↦ encodeTerm (Expr.instantiateLevelParams e info.levelParams levels)
  let (kind, hint) := match info with
    | .defnInfo d =>
      let priority := match d.hints with
        | .abbrev => toJson "abbrev"
        | .opaque => toJson "opaque"
        | .regular h => toJson h.toNat
      ("definition", priority)
    | .thmInfo _ => ("theorem", Json.null)
    | .axiomInfo _ => ("axiom", Json.null)
    | .opaqueInfo _ => ("opaque", Json.null)
    | _ => ("unsupported", Json.null)
  let row := Json.arr #[toJson (exportName name), encode info.type,
    toJson ((info.value? true).map encode), toJson kind, hint]
  IO.println ("EXPORT " ++ row.compress)

private def dumpSignature (name : Name) : CoreM Unit := do
  let info ← getConstInfo name
  let params := info.levelParams.map exportName
  let row := Json.arr #[toJson (exportName name), encodeTerm info.type, toJson params]
  IO.println ("EXPORT " ++ row.compress)

private def dumpProof (name : Name) : CoreM Unit := do
  let info ← getConstInfo name
  let some proof := info.value? true | throwError "missing proof"
  let row := Json.arr #[toJson (exportName name), encodeTerm info.type,
    toJson (info.levelParams.map exportName), encodeTerm proof]
  IO.println ("EXPORT " ++ row.compress)
