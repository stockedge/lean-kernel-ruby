import ExtensionSetup
open Lean

private def report (label : String) (env : Environment) : IO Unit := do
  let values := [firstCounter.getState env, secondCounter.getState env, scratchCounter.getState env]
  let gens := [firstCounter.getGen env, secondCounter.getGen env, env.trackedGen,
               env.toKernelEnv.trackedGen]
  let checked := Environment.ofKernelEnv env.toKernelEnv
  let shared := [sharedCounter.getState env, sharedCounter.getState checked, firstCounter.getState checked]
  IO.println s!"EXT {label} {(toJson (values ++ gens ++ shared)).compress}"

#eval show IO Unit from do
  let base ← mkEmptyEnvironment
  report "base" base
  let first := firstCounter.modifyState base (· + 1)
  report "first" first
  let same := firstCounter.setState first 1
  report "same" same
  let scratch := scratchCounter.setState same 9
  report "scratch" scratch
  let quiet := secondCounter.modifyState scratch (· + 2) (bumpGen := false)
  report "quiet" quiet
  let synced := sharedCounter.setState quiet 30
  report "synced" synced
  let branch := secondCounter.setState synced 15
  report "branch" branch
  let decl := Declaration.axiomDecl {
    name := `TestType, levelParams := [], type := mkSort .one, isUnsafe := false }
  let .ok added := branch.addDeclCore 0 10000 decl none | throw <| IO.userError "TestType"
  report "added" added
  report "restored" first
  report "sibling" (secondCounter.setState first 20)
  report "baseAgain" base
