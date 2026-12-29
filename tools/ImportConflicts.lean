-- 各モジュール単独の宣言と、二つを一緒に読み込んだときの選択結果を出力する。
private def conflictEntry (c : ConstantInfo) : Json := Id.run do
  let (kind, group) := match c with
    | .thmInfo t => ("theorem", t.all)
    | .defnInfo d => ("definition", d.all)
    | .axiomInfo _ => ("axiom", [])
    | _ => ("other", [])
  return Json.mkObj [
    ("name", toJson (exportName c.name)), ("kind", toJson kind),
    ("type", encodeTerm c.type), ("body", toJson ((c.value? true).map encodeTerm)),
    ("group", toJson (group.map exportName)), ("unsafe", toJson c.isUnsafe),
    ("levels", toJson (c.levelParams.map exportName)),
    ("deps", toJson (c.type.getUsedConstants.map exportName))]

private def readConflict (modules : List String) : IO Json := do
  let roots := modules.toArray.map fun s => {module := s.toName : Import}
  let env ← importModules roots {}
  let some info := env.find? `shared | throw <| IO.userError "missing shared"
  return conflictEntry info

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some names ← IO.getEnv "CONFLICT_MODULES" | throw <| IO.userError "missing modules"
  let modules := names.splitOn " "
  for a in modules do
    IO.println s!"ONE {a} {(← readConflict [a]).compress}"
    for b in modules do
      if a == b then continue
      try
        IO.println s!"PAIR {a} {b} {(← readConflict [a,b]).compress}"
      catch e =>
        unless e.toString.contains "already contains 'shared'" do throw e
        IO.println s!"PAIR {a} {b} null"
