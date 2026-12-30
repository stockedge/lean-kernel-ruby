import Lean.CoreM
open Lean

-- 保存形式は UTF-8 の JSON 文字列。型を変える場合は登録名の版も変える。
-- 各モジュールが書き出すのは、自分で追加した記録だけ。
initialize rubyEntries : PersistentEnvExtension String String (Array String) ←
  registerPersistentEnvExtension {
    name := `MiniLean.RubyEntriesV1
    mkInitial := pure #[]
    addImportedFn := fun _ => pure #[]
    addEntryFn := Array.push
    exportEntriesFn := id
  }

def attachRubyEntries (env : Environment) (rows : Array String) : Environment :=
  rows.foldl (fun e row => rubyEntries.addEntry e row) env

-- ModuleData は拡張ごとの型を消去している。登録名に対応する配列だけを読む。
unsafe def readRubyEntries (part : ModuleData) : Array String := Id.run do
  for (name, entries) in part.entries do
    if name == rubyEntries.name then return unsafeCast entries
  return #[]

-- IR 用 ModuleData から読む。通常 entries と同じ登録名でも別の表として扱う。
unsafe def readRubyIREntries (part : ModuleData) : Array String :=
  readRubyEntries part
