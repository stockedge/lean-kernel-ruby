module
public import Lean
public meta import Lean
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
  for (label, safety, unsafeFlag) in #[("safe", DefinitionSafety.safe, false),
      ("unsafe", DefinitionSafety.unsafe, true), ("partial", DefinitionSafety.partial, true)] do
    let job ← internal.addConstAsync `Alias .defn (exportedKind? := some .axiom)
    let sig : ConstantVal := {name := `Alias, levelParams := [], type := mkSort (.succ .one)}
    job.commitSignature sig
    let decl := Declaration.defnDecl {sig with value := mkSort .one, hints := .opaque, safety}
    let .ok done := job.asyncEnv.addDeclCore 0 10000 decl none | throwError "Alias"
    job.commitConst done (exportedInfo? := some (.axiomInfo {sig with isUnsafe := unsafeFlag}))
    job.commitCheckEnv done
    IO.println s!"VIEW alias-{label} {describe job.mainEnv `Alias} {describe (job.mainEnv.setExporting true) `Alias}"
  let partialDecl := Declaration.defnDecl {
    name := `PartialDecl, levelParams := [], type := mkSort (.succ .one), value := mkSort .one,
    hints := .opaque, safety := .partial, all := [`PartialDecl]
  }
  -- 高水準の addDecl が partial 定義を公開公理に変える経路も確かめる。
  addDecl partialDecl
  let afterAddDecl ← getEnv
  IO.println s!"VIEW addDecl-partial {describe afterAddDecl `PartialDecl} {describe (afterAddDecl.setExporting true) `PartialDecl}"
  let low ← afterAddDecl.addConstAsync `LowLevelExport .axiom (exportedKind? := some .defn)
  let lowSig : ConstantVal := {name := `LowLevelExport, levelParams := [], type := mkConst ``Nat}
  low.commitSignature lowSig
  let privateKind := (low.mainEnv.findAsync? `LowLevelExport).map (·.kind)
  let publicKind := (low.mainEnv.setExporting true |>.findAsync? `LowLevelExport).map (·.kind)
  let privateAxiom : AxiomVal := {name := `LowLevelExport, levelParams := [], type := mkConst ``Nat, isUnsafe := false}
  let .ok lowChecked := low.asyncEnv.addDeclCore 0 10000 (.axiomDecl privateAxiom) none | throwError "LowLevelExport"
  let publicDef : DefinitionVal := {name := `LowLevelExport, levelParams := [], type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .safe, all := [`LowLevelExport]}
  let badPublicDef := {publicDef with type := mkConst ``True}
  let badExportRejected ← try
    low.commitConst lowChecked (info? := some (ConstantInfo.axiomInfo privateAxiom))
      (exportedInfo? := some (ConstantInfo.defnInfo badPublicDef))
    pure false
  catch _ => pure true
  low.commitConst lowChecked (info? := some (ConstantInfo.axiomInfo privateAxiom))
    (exportedInfo? := some (ConstantInfo.defnInfo publicDef))
  let privateInfo := low.mainEnv.find? `LowLevelExport
  let publicInfo := (low.mainEnv.setExporting true).find? `LowLevelExport
  low.commitCheckEnv lowChecked
  let kernelInfo := low.mainEnv.toKernelEnv.find? `LowLevelExport
  let duplicateCommitRejected ← try
    low.commitConst lowChecked (info? := some (ConstantInfo.axiomInfo privateAxiom))
      (exportedInfo? := some (ConstantInfo.defnInfo publicDef))
    pure false
  catch _ => pure true
  IO.println s!"VIEW low-level {badExportRejected} {duplicateCommitRejected} {privateKind == some .axiom} {publicKind == some .defn} {privateInfo matches some (.axiomInfo _)} {publicInfo matches some (.defnInfo _)} {kernelInfo matches some (.axiomInfo _) }"
  let exportedKinds : Array ConstantKind := #[.axiom, .defn, .thm, .opaque, .quot, .induct, .ctor, .recursor]
  let lowNames : Array Name := #[`LowKind0, `LowKind1, `LowKind2, `LowKind3, `LowKind4, `LowKind5, `LowKind6, `LowKind7]
  for (name, kind) in lowNames.zip exportedKinds do
    let result ← afterAddDecl.addConstAsync name .axiom (exportedKind? := some kind)
    let sig : ConstantVal := {name := name, levelParams := [], type := mkConst ``Nat}
    result.commitSignature sig
    let info : AxiomVal := {name := name, levelParams := [], type := mkConst ``Nat, isUnsafe := false}
    let .ok done := result.asyncEnv.addDeclCore 0 10000 (.axiomDecl info) none | throwError "low kind"
    result.commitConst done (info? := some (.axiomInfo info)) (exportedInfo? := some (.axiomInfo info))
    result.commitCheckEnv done
  IO.println "VIEW low-kinds true"
  let lowHidden ← afterAddDecl.addConstAsync `LowHidden .axiom (exportedKind? := none)
  let hiddenSig : ConstantVal := {name := `LowHidden, levelParams := [], type := mkSort .one}
  lowHidden.commitSignature hiddenSig
  let hiddenAxiom : AxiomVal := {name := `LowHidden, levelParams := [], type := mkSort .one, isUnsafe := false}
  let .ok hiddenChecked := lowHidden.asyncEnv.addDeclCore 0 10000 (.axiomDecl hiddenAxiom) none | throwError "LowHidden"
  lowHidden.commitCheckEnv hiddenChecked
  IO.println s!"VIEW low-hidden {lowHidden.mainEnv.contains `LowHidden} {(lowHidden.mainEnv.setExporting true).contains `LowHidden} {(lowHidden.mainEnv.toKernelEnv.find? `LowHidden).isSome}"
  let plain ← mkEmptyEnvironment
  IO.println s!"VIEW plain {(plain.setExporting true).isExporting}"
