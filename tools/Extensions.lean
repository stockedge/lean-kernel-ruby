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

-- 名前、型、本体、検査済みの環境を別々の段階で読む。
#eval show IO Unit from do
  let base ← mkEmptyEnvironment
  let job ← base.addConstAsync `Example .defn
  let ty := mkSort (.succ .one)
  let value := mkSort .one
  let sig : ConstantVal := {name := `Example, levelParams := [], type := ty}
  IO.println s!"STAGE name {job.mainEnv.contains `Example} {base.contains `Example}"
  let wrongName ← try
    job.commitSignature {sig with name := `Other}
    pure false
  catch _ => pure true
  IO.println s!"STAGE wrongName {wrongName}"
  job.commitSignature sig
  let some pending := job.mainEnv.findAsync? `Example | throw <| IO.userError "signature"
  IO.println s!"STAGE signature {pending.toConstantVal.type == ty}"
  let defn := fun type body levels => Declaration.defnDecl {
    name := `Example, type, levelParams := levels, value := body, hints := .opaque, safety := .safe }
  let candidates := [
    ("kind", Declaration.axiomDecl {sig with isUnsafe := false}),
    ("levels", defn ty value [`u]),
    ("type", defn value (mkSort .zero) [])]
  for (label, d) in candidates do
    let .ok env := job.asyncEnv.addDeclCore 0 10000 d none | throw <| IO.userError label
    let rejected ← try
      job.commitConst env
      pure false
    catch _ => pure true
    IO.println s!"STAGE {label} {rejected}"
  let .ok done := job.asyncEnv.addDeclCore 0 10000 (defn ty value []) none
    | throw <| IO.userError "definition"
  job.commitConst done
  IO.println s!"STAGE body {pending.toConstantInfo.value? == some value}"
  job.commitCheckEnv done
  IO.println s!"STAGE checked {(job.mainEnv.toKernelEnv.find? `Example).isSome}"

-- 後続の定義は、先行する公理が検査済みになる前に型を公開できる。
#eval show IO Unit from do
  let base ← mkEmptyEnvironment
  let first ← base.addConstAsync `A .axiom
  let second ← first.mainEnv.addConstAsync `B .defn
  let a : ConstantVal := {name := `A, levelParams := [], type := mkSort .one}
  let b : ConstantVal := {name := `B, levelParams := [], type := mkSort .one}
  second.commitSignature b
  let env := second.mainEnv
  IO.println s!"MULTI names {env.contains `A} {env.contains `B} {env.contains `C}"
  IO.println s!"MULTI older {first.mainEnv.contains `A} {first.mainEnv.contains `B}"
  let some pending := env.findAsync? `B | throw <| IO.userError "missing B"
  IO.println s!"MULTI early {pending.toConstantVal.type == b.type}"
  let .ok e1 := first.asyncEnv.addDeclCore 0 10000 (.axiomDecl {a with isUnsafe := false}) none
    | throw <| IO.userError "A"
  first.commitCheckEnv e1
  let defn := Declaration.defnDecl {b with value := mkConst `A, hints := .opaque, safety := .safe}
  let .ok e2 := second.asyncEnv.addDeclCore 0 10000 defn none | throw <| IO.userError "B"
  second.commitCheckEnv e2
  let .ok value := Kernel.whnf env {} (mkConst `B) | throw <| IO.userError "whnf"
  IO.println s!"MULTI body {pending.toConstantInfo.value? == some (mkConst `A)} {value == mkConst `A}"
