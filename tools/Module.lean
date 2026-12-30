-- 通常の宣言表とは別に、実行用の .ir が持つ補助名の一覧を読み取る。
-- .ir は .ir.sig とオブジェクトを共有するため、この順序でまとめて開く。
private def irExtraNames (name : Name) : IO (Option (Array Name)) := do
  let file ← findOLean name
  let sig := file.withExtension "ir.sig"
  unless ← sig.pathExists do return none
  let parts ← readModuleDataParts #[sig, file.withExtension "ir"]
  let some (data, _) := parts.back? | throw <| IO.userError s!"missing IR data for {name}"
  return some data.extraConstNames

set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let env ← getEnv
  let target := ((← IO.getEnv "REPLAY_MODULE").getD "Init.Prelude").toName
  -- 補助コードが import した Lean.CoreM の宣言を公開表に混ぜない。
  let roots ← match ← IO.getEnv "REPLAY_IMPORTS" with
    | none => pure #[{module := target, isExported := true : Import}]
    | some raw =>
      let .ok json := Json.parse raw | throwError "invalid imports"
      if let .ok rows := fromJson? (α := Array (String × Bool × Bool × Bool)) json then
        pure (rows.map fun (n, pub, all, isMeta) =>
          {module := n.toName, isExported := pub, importAll := all, isMeta : Import})
      else
        let .ok rows := fromJson? (α := Array (String × Bool × Bool)) json | throwError "invalid imports"
        pure (rows.map fun (n, pub, all) => {module := n.toName, isExported := pub, importAll := all : Import})
  let imported ← importModules roots {} (level := .exported)
  let exported := imported.setExporting true
  -- モジュールは依存先が先に並ぶ。逆順にたどると必要な集合が一度で決まる。
  let mut needed : NameSet := ({} : NameSet).insert target
  for root in roots do needed := needed.insert root.module
  for i in [:env.header.moduleNames.size] do
    let idx := env.header.moduleNames.size - 1 - i
    if needed.contains env.header.moduleNames[idx]! then
      for dep in env.header.moduleData[idx]!.imports do
        needed := needed.insert dep.module
  let edge := fun (i : Import) => (exportName i.module, i.isExported, i.importAll)
  let inputEdge := fun (i : Import) => (exportName i.module, i.isExported, i.importAll, i.isMeta)
  IO.println ("ROOTS " ++ (toJson (roots.map inputEdge)).compress)
  IO.println ("IMODULES " ++ (toJson (imported.header.moduleNames.map exportName)).compress)
  let effective := imported.header.modules.filter (·.hasData)
  IO.println ("EFFECTIVE " ++ (toJson (effective.map fun m => edge m.toImport)).compress)
  -- 個々のモジュールの公開表を取得する。経路の合成は Ruby 側で行う。
  let direct := (env.header.moduleNames.filter needed.contains).map fun n =>
    {module := n, isExported := true : Import}
  let surfaces ← importModules direct {} (level := .exported)
  for name in surfaces.header.moduleNames, data in surfaces.header.moduleData do
    let declarations := data.constants.map fun c =>
      let kind := match c with
        | .axiomInfo a => if a.isUnsafe then "unsafe_axiom" else "axiom"
        | _ => "full"
      (exportName c.name, kind)
    IO.println ("SURFACE " ++ (Json.arr #[toJson (exportName name), toJson declarations]).compress)
  let outputPath ← IO.getEnv "REPLAY_OUTPUT"
  let path := outputPath.getD s!"tmp/{target}/modules.jsonl"
  let file ← IO.FS.Handle.mk path .write
  IO.println ("MODULES " ++ (toJson (env.header.moduleNames.map exportName)).compress)
  -- 対象外のモジュールにも同名の宣言がある場合、先に登録された出所を記録する。
  let mut wanted : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if needed.contains name then
      for c in data.constants do wanted := wanted.insert c.name
      for n in data.extraConstNames do wanted := wanted.insert n
      let ir ← irExtraNames name
      for n in ir.getD #[] do wanted := wanted.insert n
      let tables := Json.arr #[toJson (exportName name), toJson (data.extraConstNames.map exportName),
        toJson (ir.map fun ns => ns.map exportName)]
      IO.println ("IRNAMES " ++ tables.compress)
  -- 非公開の定義が利用側では出所だけを持つ補助名になる場合もある。
  for n in wanted do
    if let some idx := imported.toKernelEnv.importedExtraConsts.findExtraModIdxCached? n then
      let actual := (imported.toKernelEnv.getModuleIdxFor? n).map ModuleIdx.toNat
      IO.println ("IEXTRA " ++ (Json.arr #[toJson (exportName n), toJson idx, toJson actual]).compress)
  for name in env.header.moduleNames, data in env.header.moduleData do
    for n in data.extraConstNames do
      if wanted.contains n then
        let origin := (env.toKernelEnv.getModuleIdxFor? n).map ModuleIdx.toNat
        let row := Json.arr #[toJson (exportName name), toJson (exportName n), toJson origin,
          toJson (env.toKernelEnv.find? n).isSome]
        IO.println ("CODEGEN " ++ row.compress)
    unless needed.contains name do
      for c in data.constants do
        if wanted.contains c.name then
          IO.println ("EXTRA " ++ (toJson [exportName name, exportName c.name]).compress)
  let mut count := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless needed.contains name do continue
    IO.println ("EDGES " ++ (Json.arr #[toJson (exportName name), toJson (data.imports.map inputEdge)]).compress)
    let entries := data.constants
    for c in entries do
      let origin := (env.toKernelEnv.getModuleIdxFor? c.name).map ModuleIdx.toNat
      let entry := (exportEntry c).setObjVal! "origin" (toJson origin)
      let importedOrigin := (imported.toKernelEnv.getModuleIdxFor? c.name).map ModuleIdx.toNat
      let entry := entry.setObjVal! "importedOrigin" (toJson importedOrigin)
      -- 同名の定理は証明が異なることがある。採用された証明との一致は
      -- Ruby がモジュール順に候補を選んだ後で確認する。
      let visibilityOf := fun (view : Environment) => show CoreM (String × Bool) from do
        match view.find? c.name with
        | none => pure ("hidden", true)
        | some p =>
          unless p.type == c.type && p.levelParams == c.levelParams do
            throwError "unexpected public signature for {c.name}"
          match p, c with
          | .axiomInfo a, _ => pure ((if a.isUnsafe then "unsafe_axiom" else "axiom"), true)
          | .thmInfo selected, .thmInfo candidate =>
            unless selected.all == candidate.all do
              throwError "unexpected theorem group for {c.name}"
            pure ("full", selected.value == candidate.value)
          | _, _ =>
            unless p.ctorIdx == c.ctorIdx && p.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
              throwError "unexpected public declaration for {c.name}"
            pure ("full", true)
      let (visibility, publicMatch) ← visibilityOf exported
      let (internal, internalMatch) ← visibilityOf (imported.setExporting false)
      let entry := entry.setObjVal! "visibility" (toJson visibility)
      let entry := entry.setObjVal! "internal" (toJson internal)
      let entry := if internalMatch then entry else
        entry.setObjVal! "differentProof" (toJson true)
      let entry := if publicMatch then entry else
        entry.setObjVal! "differentPublicProof" (toJson true)
      -- 同じ命題でも、どのモジュールの束縛名と暗黙指定が残るかを区別する。
      let matchesType := fun (view : Environment) =>
        (view.find? c.name).all fun p => Expr.equal p.type c.type
      let entry := if matchesType (imported.setExporting false) then entry else
        entry.setObjVal! "differentType" (toJson true)
      let entry := if matchesType exported then entry else
        entry.setObjVal! "differentPublicType" (toJson true)
      file.putStrLn (Json.arr #[toJson (exportName name), entry]).compress
    count := count + entries.size
  file.flush
  IO.println s!"EXPORTED {count}"
