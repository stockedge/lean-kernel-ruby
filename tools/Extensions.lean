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

private def reportAsync (label : String) (env : Environment) : IO Unit := do
  let values := [secondCounter.getState env, env.trackedGen, sharedCounter.getState env,
    sharedCounter.getState env (asyncMode := .local),
    mainView.getState env (asyncDecl := `Job), workerView.getState env (asyncDecl := `Job),
    mainView.getState env (asyncMode := .sync), workerView.getState env (asyncMode := .sync)]
  IO.println s!"ASYNC {label} {(toJson values).compress}"

#eval show IO Unit from do
  let base ← mkEmptyEnvironment
  let job ← base.addConstAsync `Job .axiom
  let worker := secondCounter.setState job.asyncEnv 99
  let worker := sharedCounter.modifyState worker (· + 7)
  let worker := workerView.modifyState worker (fun _ => 23) (asyncDecl := `Job)
  let decl := Declaration.axiomDecl {
    name := `Job, levelParams := [], type := mkSort .one, isUnsafe := false }
  let .ok done := worker.addDeclCore 0 10000 decl none | throw <| IO.userError "Job"
  job.commitCheckEnv done
  reportAsync "joined" job.mainEnv
  let main := mainView.modifyState job.mainEnv (fun _ => 42) (asyncDecl := `Job)
  let main := sharedCounter.modifyState main (· * 2)
  reportAsync "updated" main
  reportAsync "worker" done
