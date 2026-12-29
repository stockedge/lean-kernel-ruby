module
public import Lean.CoreM
public meta import Lean.CoreM
open Lean
meta section

private def describe (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo _) => "definition"
  | some (.axiomInfo a) => if a.isUnsafe then "unsafe" else "axiom"
  | some _ => "other"
  | none => "missing"

#eval show CoreM Unit from do
  let base := (← getEnv).setExporting false
  unless base.header.isModule do throwError "expected module"
  let hidden ← base.addConstAsync `Hidden .axiom (exportedKind? := none)
  let env := hidden.mainEnv
  IO.println s!"VIEW hidden {env.contains `Hidden} {(env.setExporting true).contains `Hidden}"
  let d := Declaration.axiomDecl {name := `Hidden, levelParams := [], type := mkSort .one, isUnsafe := false}
  let .ok done := hidden.asyncEnv.addDeclCore 0 10000 d none | throwError "Hidden"
  hidden.commitCheckEnv done
  let proof ← env.addConstAsync `Fact .thm (exportedKind? := some .axiom)
  let sig : ConstantVal := {name := `Fact, levelParams := [], type := mkConst ``True}
  proof.commitSignature sig
  let exported := proof.mainEnv.setExporting true
  IO.println s!"VIEW early {describe exported `Fact} {describe exported `Hidden}"
  let thm := Declaration.thmDecl {sig with value := mkConst ``True.intro}
  let .ok checked := proof.asyncEnv.addDeclCore 0 10000 thm none | throwError "Fact"
  proof.commitCheckEnv checked
  let internal := exported.setExporting false
  IO.println s!"VIEW private {describe internal `Fact} {describe internal `Hidden}"
  IO.println s!"VIEW public {describe exported `Fact} {describe exported `Hidden}"
  IO.println s!"VIEW kernel {(exported.toKernelEnv.find? `Hidden).isSome} {(exported.toKernelEnv.find? `Fact).isSome}"
  for unsafeFlag in [false, true] do
    let job ← internal.addConstAsync `Alias .defn (exportedKind? := some .axiom)
    let sig : ConstantVal := {name := `Alias, levelParams := [], type := mkSort (.succ .one)}
    job.commitSignature sig
    let safety := if unsafeFlag then DefinitionSafety.unsafe else DefinitionSafety.safe
    let decl := Declaration.defnDecl {sig with value := mkSort .one, hints := .opaque, safety}
    let .ok done := job.asyncEnv.addDeclCore 0 10000 decl none | throwError "Alias"
    job.commitConst done (exportedInfo? := some (.axiomInfo {sig with isUnsafe := unsafeFlag}))
    job.commitCheckEnv done
    IO.println s!"VIEW alias {describe job.mainEnv `Alias} {describe (job.mainEnv.setExporting true) `Alias}"
  let plain ← mkEmptyEnvironment
  IO.println s!"VIEW plain {(plain.setExporting true).isExporting}"
