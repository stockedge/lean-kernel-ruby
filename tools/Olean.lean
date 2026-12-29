-- Ruby が作った式の表を、子から親の順で Lean の式に戻す。
namespace RubyModule

private abbrev Decode := Except String

private def nameOf (j : Json) : Decode Name := do
  let mut n := Name.anonymous
  for part in ← j.getArr? do
    match part with
    | .str s => n := .str n s
    | _ => n := .num n (← part.getNat?)
  return n

private partial def levelOf (j : Json) : Decode Level := do
  if let .ok n := j.getNat? then return Nat.repeat Level.succ n .zero
  match ← j.getArr? with
  | #[.str "param", n] => return .param (← nameOf n)
  | #[.str "succ", a] => return .succ (← levelOf a)
  | #[.str "max", a, b] => return .max (← levelOf a) (← levelOf b)
  | #[.str "imax", a, b] => return .imax (← levelOf a) (← levelOf b)
  | _ => throw "invalid universe"

private def binderOf : String → Decode BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | _ => throw "invalid binder"

private def exprOf (nodes : Array Expr) (j : Json) : Decode Expr := do
  let ref := fun (i : Json) => do
    let some e := nodes[← i.getNat?]? | throw "invalid node index"
    pure e
  match ← j.getArr? with
  | #[.str "var", i] => return mkBVar (← i.getNat?)
  | #[.str "nat", n] => return mkRawNatLit (← n.getNat?)
  | #[.str "str", s] => return mkStrLit (← s.getStr?)
  | #[.str "sort", u] => return mkSort (← levelOf u)
  | #[.str "const", n, us] => return mkConst (← nameOf n) (← (← us.getArr?).toList.mapM levelOf)
  | #[.str "app", f, x] => return mkApp (← ref f) (← ref x)
  | #[.str "proj", n, i, x] => return mkProj (← nameOf n) (← i.getNat?) (← ref x)
  | #[.str "mdata", d, x] => return mkMData (← ReplayMetadata.decode d) (← ref x)
  | #[.str "let", t, v, b, n, flag] =>
    return .letE (← nameOf n) (← ref t) (← ref v) (← ref b) (← flag.getBool?)
  | #[.str tag, t, b, n, .str bi] =>
    let ctor ← match tag with
      | "pi" => pure mkForall
      | "lam" => pure mkLambda
      | _ => throw "invalid binding"
    return ctor (← nameOf n) (← binderOf bi) (← ref t) (← ref b)
  | _ => throw "invalid expression"

private def termOf (j : Json) : Decode Expr := do
  let mut nodes := #[]
  for row in ← j.getArr? do
    nodes := nodes.push (← exprOf nodes row)
  let some root := nodes.back? | throw "empty expression"
  return root

private def header (row : Json) : Decode ConstantVal := do
  return ⟨← nameOf (← row.getObjVal? "name"),
          ← (← row.getObjValAs? (List Json) "levels").mapM nameOf,
          ← termOf (← row.getObjVal? "type")⟩

private def groupOf (row : Json) : Decode (List Name) := do
  (← row.getObjValAs? (List Json) "group").mapM nameOf

private def definitionOf (row : Json) : Decode DefinitionVal := do
  let safety ← match ← row.getObjValAs? String "safety" with
    | "unsafe" => pure DefinitionSafety.unsafe
    | "partial" => pure DefinitionSafety.partial
    | "safe" => pure DefinitionSafety.safe
    | _ => throw "invalid safety"
  let hints ← match ← row.getObjVal? "hint" with
    | .str "opaque" => pure ReducibilityHints.opaque
    | .str "abbrev" => pure ReducibilityHints.abbrev
    | h => pure (ReducibilityHints.regular (← h.getNat?).toUInt32)
  return ⟨← header row, ← termOf (← row.getObjVal? "value"), hints, safety, ← groupOf row⟩

private def familyOf (row : Json) : Decode InductiveType := do
  let h ← header row
  let ctors ← (← row.getObjValAs? (List Json) "ctors").mapM fun c => do
    let v ← header c
    pure (Constructor.mk v.name v.type)
  return ⟨h.name, h.type, ctors⟩

private def declarationOf (row : Json) : Decode Declaration := do
  let kind ← row.getObjValAs? String "kind"
  if kind == "quotient" then return .quotDecl
  if kind == "mutual" then
    return .mutualDefnDecl (← (← row.getObjValAs? (List Json) "members").mapM definitionOf)
  let h ← header row
  let restricted := (← row.getObjValAs? String "safety") == "unsafe"
  match kind with
  | "axiom" => return .axiomDecl ⟨h, restricted⟩
  | "definition" => return .defnDecl (← definitionOf row)
  | "theorem" => return .thmDecl ⟨h, ← termOf (← row.getObjVal? "value"), ← groupOf row⟩
  | "opaque" => return .opaqueDecl ⟨h, ← termOf (← row.getObjVal? "value"), restricted, ← groupOf row⟩
  | "inductive" =>
    let types ← (← row.getObjValAs? (List Json) "members").mapM familyOf
    return .inductDecl h.levelParams (← row.getObjValAs? Nat "params") types restricted
  | _ => throw "invalid declaration"

private def loadImports (imports : Array Import) : IO Environment := do
  if imports.isEmpty then return ← mkEmptyEnvironment
  initSearchPath (← findSysroot)
  importModules imports {}

private def loadRoots (roots : List String) : IO Environment :=
  loadImports (roots.toArray.map fun n => {module := n.toName : Import})

-- 保存時にも公式カーネルを通す。構成子と再帰子は帰納型から再生成する。
def save (source target moduleName : String) (roots : List String) : IO Unit := do
  let base ← loadRoots roots
  if base.header.moduleNames.contains moduleName.toName then
    throw <| IO.userError "cyclic module import"
  let expected ← IO.ofExcept (Json.parse (← IO.FS.readFile (source ++ ".imports")) >>=
    fromJson? (α := List String))
  for name in expected do
    unless base.header.moduleNames.contains name.toName do
      throw <| IO.userError s!"missing module in import closure: {name}"
  let mut env := base.setMainModule moduleName.toName
  for line in ← IO.FS.lines source do
    let decl ← IO.ofExcept (Json.parse line >>= declarationOf)
    match env.addDeclCore 0 0 decl none with
    | .ok next => env := next
    | .error _ => throw <| IO.userError s!"kernel rejected {decl.getTopLevelNames}"
  writeModule env target false

-- 公式のローダーで推移的な依存先を一度ずつ読み、空のモジュールも表に残す。
private unsafe def dump (target : String) (names : Array String) (parts : Array ModuleData) : IO Unit := do
  unless names.size == parts.size do throw <| IO.userError "module table size mismatch"
  IO.FS.withFile target .write fun out => do
    out.putStrLn (toJson names).compress
    for part in parts, idx in [:names.size] do
      for c in part.constants do
        out.putStrLn (Json.arr #[toJson idx, exportEntry c]).compress

unsafe def load (target : String) (roots : List String) : IO Unit := do
  let env ← loadRoots roots
  dump target (env.header.moduleNames.map exportName) env.header.moduleData

unsafe def read (source target moduleName : String) : IO Unit := do
  let (data, _) ← readModuleData source
  let deps ← loadImports data.imports
  let names := deps.header.moduleNames.map exportName
  if names.contains moduleName then throw <| IO.userError "cyclic module import"
  dump target (names.push moduleName) (deps.header.moduleData.push data)

end RubyModule

unsafe def main (args : List String) : IO Unit := do
  match args with
  | "save" :: source :: target :: mod :: roots => RubyModule.save source target mod roots
  | ["read", source, target, mod] => RubyModule.read source target mod
  | "import" :: target :: roots => RubyModule.load target roots
  | _ => throw <| IO.userError "invalid module arguments"
