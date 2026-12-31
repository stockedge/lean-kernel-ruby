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

private partial def nameParts : Name → List Json
  | .anonymous => []
  | .str parent part => nameParts parent ++ [.str part]
  | .num parent part => nameParts parent ++ [toJson part]

private def nameJson (name : Name) : Json := .arr (nameParts name).toArray

private def nameRoundTrip (name : Name) : Bool :=
  match nameOf (nameJson name) with
  | .ok restored => restored == name
  | .error _ => false

#guard nameRoundTrip .anonymous
#guard nameRoundTrip (.str .anonymous "_")
#guard nameRoundTrip (.str .anonymous "a.b")
#guard nameRoundTrip (.str (.str .anonymous "a") "b")
#guard nameRoundTrip (.str .anonymous "2")
#guard nameRoundTrip (.num .anonymous 2)

private def positionOf (json : Json) : Decode String.Pos.Raw := do
  let byteIdx ← json.getObjValAs? Nat "byteIdx"
  return { byteIdx }

private def positionJson (pos : String.Pos.Raw) : Json :=
  Json.mkObj [("byteIdx", toJson pos.byteIdx)]

private def substringOf (json : Json) : Decode Substring.Raw := do
  let str ← json.getObjValAs? String "str"
  let startPos ← positionOf (← json.getObjVal? "startPos")
  let stopPos ← positionOf (← json.getObjVal? "stopPos")
  return ⟨str, startPos, stopPos⟩

private def substringJson (value : Substring.Raw) : Json := Json.mkObj [
  ("str", toJson value.str), ("startPos", positionJson value.startPos),
  ("stopPos", positionJson value.stopPos)
]

private def sourceInfoOf (json : Json) : Decode SourceInfo := do
  if json == .str "none" then return .none
  if let .ok fields := json.getObjVal? "synthetic" then
    return .synthetic (← positionOf (← fields.getObjVal? "pos"))
      (← positionOf (← fields.getObjVal? "endPos"))
      (← fields.getObjValAs? Bool "canonical")
  if let .ok fields := json.getObjVal? "original" then
    return .original (← substringOf (← fields.getObjVal? "leading"))
      (← positionOf (← fields.getObjVal? "pos"))
      (← substringOf (← fields.getObjVal? "trailing"))
      (← positionOf (← fields.getObjVal? "endPos"))
  throw "invalid Syntax SourceInfo"

private def sourceInfoJson : SourceInfo → Json
  | .none => .str "none"
  | .synthetic pos endPos canonical => Json.mkObj [("synthetic", Json.mkObj [
      ("pos", positionJson pos), ("endPos", positionJson endPos), ("canonical", toJson canonical)])]
  | .original leading pos trailing endPos => Json.mkObj [("original", Json.mkObj [
      ("leading", substringJson leading), ("pos", positionJson pos),
      ("trailing", substringJson trailing), ("endPos", positionJson endPos)])]

private def preResolvedOf (json : Json) : Decode (List Syntax.Preresolved) := do
  let entries ← json.getArr?
  entries.toList.mapM fun entry => do
    if let .ok name := entry.getObjVal? "namespace" then
      return .namespace (← nameOf name)
    if let .ok fields := entry.getObjVal? "decl" then
      return .decl (← nameOf (← fields.getObjVal? "name"))
        (← fields.getObjValAs? (List String) "fields")
    throw "invalid Syntax pre-resolved entry"

private def preResolvedJson : Syntax.Preresolved → Json
  | .namespace name => Json.mkObj [("namespace", nameJson name)]
  | .decl name fields => Json.mkObj [("decl", Json.mkObj [
      ("name", nameJson name), ("fields", toJson fields)])]

private partial def syntaxOf (json : Json) : Decode Syntax := do
  if json == .str "missing" then return .missing
  let object ← json.getObj?
  if object.size != 1 then throw "invalid Syntax value"
  let (tag, fields) := object.toList.head!
  match tag with
  | "atom" => do
    let info ← sourceInfoOf (← fields.getObjVal? "info")
    let val ← fields.getObjValAs? String "val"
    return .atom info val
  | "node" => do
    let info ← sourceInfoOf (← fields.getObjVal? "info")
    let kind ← nameOf (← fields.getObjVal? "kind")
    let args ← (← fields.getObjValAs? (Array Json) "args").mapM syntaxOf
    return .node info kind args
  | "ident" => do
    let info ← sourceInfoOf (← fields.getObjVal? "info")
    let rawVal ← substringOf (← fields.getObjVal? "rawVal")
    let val ← nameOf (← fields.getObjVal? "val")
    let preresolved ← preResolvedOf (← fields.getObjVal? "preresolved")
    return .ident info rawVal val preresolved
  | _ => throw "invalid Syntax constructor"

private partial def syntaxJson : Syntax → Json
  | .missing => .str "missing"
  | .atom info val => Json.mkObj [("atom", Json.mkObj [
      ("info", sourceInfoJson info), ("val", toJson val)])]
  | .node info kind args => Json.mkObj [("node", Json.mkObj [
      ("info", sourceInfoJson info), ("kind", nameJson kind),
      ("args", toJson (args.map syntaxJson))])]
  | .ident info rawVal val preresolved => Json.mkObj [("ident", Json.mkObj [
      ("info", sourceInfoJson info), ("rawVal", substringJson rawVal),
      ("val", nameJson val), ("preresolved", toJson (preresolved.map preResolvedJson))])]

private def optionValueOf (json : Json) : Decode DataValue := do
  let pair ← json.getArr?
  if pair.size != 2 then throw "invalid option value"
  let kind := pair[0]!
  let raw := pair[1]!
  match kind with
  | .str "bool" => return .ofBool (← raw.getBool?)
  | .str "string" => return .ofString (← raw.getStr?)
  | .str "nat" => return .ofNat (← raw.getNat?)
  | .str "int" => return .ofInt (← raw.getInt?)
  | .str "name" =>
    let name ← match raw with
      | .str parts => pure <| (parts.splitOn ".").foldl (fun n part => Name.str n part) Name.anonymous
      | .arr parts => parts.toList.foldlM (init := Name.anonymous) fun n part => do
          match part with
          | .str s => pure <| Name.str n s
          | .num _ => pure <| Name.num n (← part.getNat?)
          | _ => throw "invalid Name option component"
      | _ => throw "invalid Name option value"
    return .ofName name
  | .str "syntax" => return .ofSyntax (← syntaxOf raw)
  | _ => throw "unknown option value type"

private def optionValueJson : DataValue → Json
  | .ofBool value => Json.arr #[.str "bool", toJson value]
  | .ofString value => Json.arr #[.str "string", toJson value]
  | .ofNat value => Json.arr #[.str "nat", toJson value]
  | .ofInt value => Json.arr #[.str "int", toJson value]
  | .ofName value => Json.arr #[.str "name", nameJson value]
  | .ofSyntax value => Json.arr #[.str "syntax", syntaxJson value]

private def encodeOptions (options : Options) : IO Json := do
  let mut fields := []
  for (name, value) in options do
    fields := (name.toString, optionValueJson value) :: fields
  return Json.mkObj fields

private def optionsOf (json : String) : IO Options := do
  let obj ← IO.ofExcept (Json.parse json >>= Json.getObj?)
  let mut opts : Options := {}
  for (key, value) in obj.toList do
    let name := (key.splitOn ".").foldl (fun n part => Name.str n part) Name.anonymous
    opts := opts.insert name (← IO.ofExcept (optionValueOf value))
  return opts

private def loadImports (imports : Array Import) (level := OLeanLevel.private)
    (options : Options := {}) : IO Environment := do
  if imports.isEmpty then return ← mkEmptyEnvironment
  let paths := (← IO.getEnv "RUBY_LEAN_PATH").getD ""
  initSearchPath (← findSysroot) (System.SearchPath.parse paths)
  importModules imports options (level := level)

private def readRoots (path : String) : IO (Array Import) := do
  let rows ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= Json.getArr?)
  rows.mapM fun row => do
    let .arr #[parts, .bool publish, .bool all, .bool metaFlag] := row
      | throw <| IO.userError "invalid import"
    return { module := ← IO.ofExcept (nameOf parts), isExported := publish, importAll := all, isMeta := metaFlag }

-- import all で得た非公開名は次のモジュールに公開できない。
private def publicRoots (roots : Array Import) : Array Import :=
  (roots.filter (·.isExported)).map fun i => { i with importAll := false }

private def checkRows (base : Environment) (source : String) : IO Environment := do
  let mut env := base
  for line in ← IO.FS.lines source do
    let decl ← IO.ofExcept (Json.parse line >>= declarationOf)
    match env.addDeclCore 0 0 decl none with
    | .ok next => env := next
    | .error _ => throw <| IO.userError s!"kernel rejected {decl.getTopLevelNames}"
  return env

-- 保存時にも公式カーネルを通す。構成子と再帰子は帰納型から再生成する。
def save (source target moduleName : String) : IO Unit := do
  let mod ← IO.ofExcept (Json.parse moduleName >>= nameOf)
  let roots ← readRoots (source ++ ".roots")
  let surface := source ++ ".public"
  let split ← System.FilePath.pathExists surface
  let base ← loadImports roots (if split then .exported else .private)
  if base.header.moduleNames.contains mod then
    throw <| IO.userError "cyclic module import"
  let expected ← IO.ofExcept (Json.parse (← IO.FS.readFile (source ++ ".imports")) >>=
    Json.getArr?)
  for parts in expected do
    let name ← IO.ofExcept (nameOf parts)
    unless base.header.moduleNames.contains name do
      throw <| IO.userError s!"missing module in import closure: {name}"
  let env ← checkRows (base.setMainModule mod) source
  let entries ← IO.ofExcept (Json.parse (← IO.FS.readFile (source ++ ".entries")))
  let rows := fun level => IO.ofExcept (entries.getObjValAs? (Array String) level)
  let env := attachRubyEntries env (← rows "private")
  unless split do
    return ← writeModule env target false
  -- 公開する本体が非公開の宣言に依存していれば、ここで検査に失敗する。
  let visible ← loadImports (publicRoots roots) .exported
  let exposed ← checkRows (visible.setMainModule mod) surface
  let pubEnv := attachRubyEntries exposed (← rows "exported")
  let serverEnv := attachRubyEntries exposed (← rows "server")
  let pub := { (← mkModuleData pubEnv) with isModule := true, imports := roots }
  let server := { (← mkModuleData serverEnv) with isModule := true, imports := roots }
  let priv := { (← mkModuleData env) with isModule := true, imports := roots }
  saveModuleDataParts mod #[
    (target, pub), (OLeanLevel.server.adjustFileName target, server),
    (OLeanLevel.private.adjustFileName target, priv)]

private def visibility (pub : ModuleData) : NameMap String := Id.run do
  let mut access : NameMap String := {}
  for c in pub.constants do
    let mode := match c with
      | .axiomInfo a => if a.isUnsafe then "unsafe_axiom" else "axiom"
      | _ => "full"
    access := access.insert c.name mode
  return access

-- 依存先は公式ローダーが選んだ表を使う。通常の宣言表には補助名を混ぜない。
private def importedExtras (env : Environment) : Array (String × Nat) :=
  env.toKernelEnv.importedExtraConsts.foldlEntriesM (m := Id)
    (fun rows name entry => rows.push (exportName name, entry.2)) #[]

-- ファイルを直接開く場合、最後のモジュールだけは import 表に入っていない。
private unsafe def fileDataExtras (source : System.FilePath) (parts : Array (ModuleData × CompactedRegion))
    (part : ModuleData) (level : OLeanLevel) : IO (Array Name × ModuleData) := do
  let sig := source.withExtension "ir.sig"
  let ir := source.withExtension "ir"
  if part.isModule && level != .exported && (← sig.pathExists) then
    let irParts ← readModuleDataParts #[sig, ir]
    let some (irData, _) := irParts.back? | throw <| IO.userError "missing IR data"
    return (irData.extraConstNames, irData)
  -- ImportedModule.mainModule? と同じく、private は private、他の範囲は exported を選ぶ。
  let irData := if level == .private then part else (parts[0]?.map Prod.fst).getD part
  return (irData.extraConstNames, irData)

-- 内部用の宣言を再検査する場合も、各モジュールの公開表を個別に参照する。
private unsafe def dump (target : String) (names : Array Name) (parts : Array ModuleData)
    (extras : Array (String × Nat))
    (exportedEntries serverEntries : Array (Array String))
    (irEntries : Array (Array String))
    (surface : Option ModuleData := none) : IO Unit := do
  unless names.size == parts.size do throw <| IO.userError "module table size mismatch"
  unless names.size == exportedEntries.size && names.size == serverEntries.size && names.size == irEntries.size do
    throw <| IO.userError "extension module table size mismatch"
  IO.FS.withFile target .write fun out => do
    let edges := parts.map fun part => part.imports.map fun i =>
      Json.arr #[toJson (exportName i.module), toJson i.isExported, toJson i.importAll, toJson i.isMeta]
    let entries := parts.map readRubyEntries
    out.putStrLn (Json.mkObj [
      ("names", toJson (names.map exportName)),
      ("edges", toJson edges),
      ("entries", toJson entries),
      ("exportedEntries", toJson exportedEntries),
      ("serverEntries", toJson serverEntries),
      ("irEntries", toJson irEntries),
      ("extras", toJson extras)
    ]).compress
    for part in parts, name in names, idx in [:names.size] do
      let mut access : NameMap String := {}
      if part.isModule then
        if let some pub := if idx + 1 == parts.size then surface else none then
          access := visibility pub
        else
          let (pub, _) ← readModuleData (← findOLean name)
          access := visibility pub
      for c in part.constants do
        let mut row := exportEntry c
        let mode := if part.isModule then (access.find? c.name).getD "hidden" else "full"
        row := row.setObjVal! "visibility" (toJson mode)
        out.putStrLn (Json.arr #[toJson idx, row]).compress

private def viewOf : String → IO OLeanLevel
  | "private" => pure .private
  | "server" => pure .server
  | "exported" => pure .exported
  | _ => throw <| IO.userError "invalid module view"

unsafe def load (target view optionsJson : String) : IO Unit := do
  let roots ← readRoots (target ++ ".roots")
  let level ← viewOf view
  let options ← optionsOf optionsJson
  let env ← loadImports roots level options
  let exportedEntries := env.header.moduleNames.mapIdx fun idx _ =>
    rubyEntries.getModuleEntries env idx .exported
  let serverEntries := env.header.moduleNames.mapIdx fun idx _ =>
    rubyEntries.getModuleEntries env idx .server
  let irEntries := env.header.moduleNames.mapIdx fun idx _ =>
    rubyEntries.getModuleIREntries env idx
  dump target env.header.moduleNames env.header.moduleData (importedExtras env)
    exportedEntries serverEntries irEntries

unsafe def read (source target moduleName view optionsJson : String) : IO Unit := do
  let mod ← IO.ofExcept (Json.parse moduleName >>= nameOf)
  let level ← viewOf view
  let options ← optionsOf optionsJson
  let server := OLeanLevel.server.adjustFileName source
  let mut files := #[System.FilePath.mk source]
  if level != .exported && (← server.pathExists) then
    files := files.push server
    if level == .private then files := files.push (OLeanLevel.private.adjustFileName source)
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError "missing module data"
  if data.isModule && level != .exported && parts.size == 1 then
    throw <| IO.userError "missing server module data"
  let roots := if data.isModule && level != .private then publicRoots data.imports else data.imports
  let deps ← loadImports roots level options
  let names := deps.header.moduleNames
  if names.contains mod then throw <| IO.userError "cyclic module import"
  let (localNames, sourceIR) ← fileDataExtras source parts data level
  let extras := importedExtras deps ++ localNames.map (fun name => (exportName name, names.size))
  let importedIR := names.mapIdx fun idx _ => rubyEntries.getModuleIREntries deps idx
  let irEntries := importedIR.push (readRubyIREntries sourceIR)
  let moduleBase := if level == .private then data else (parts[0]?.map Prod.fst).getD data
  let moduleServer := if level == .server then data else moduleBase
  let exportedEntries := names.mapIdx fun idx _ => rubyEntries.getModuleEntries deps idx .exported
  let serverEntries := names.mapIdx fun idx _ => rubyEntries.getModuleEntries deps idx .server
  dump target (names.push mod) (deps.header.moduleData.push data)
    extras (exportedEntries.push (readRubyEntries moduleBase))
    (serverEntries.push (readRubyEntries moduleServer)) irEntries (parts[0]?.map Prod.fst)

unsafe def optionsRoundTrip (optionsJson : String) : IO Unit := do
  IO.println (← encodeOptions (← optionsOf optionsJson)).compress

end RubyModule

unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["save", source, target, mod] => RubyModule.save source target mod
  | ["read", source, target, mod, view, optionsJson] => RubyModule.read source target mod view optionsJson
  | ["import", target, view, optionsJson] => RubyModule.load target view optionsJson
  | ["options-roundtrip", optionsJson] => RubyModule.optionsRoundTrip optionsJson
  | _ => throw <| IO.userError "invalid module arguments"
