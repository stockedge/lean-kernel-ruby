import Lean

open Lean

private def declType : Expr := .sort (.succ .zero)
private def mkDef (name : Name) (safety : DefinitionSafety) (value : Expr)
    (all : List Name := [name]) : DefinitionVal :=
  { name, levelParams := [], type := declType, value, hints := .opaque, safety, all }

private def selfValue (name : Name) : Expr := .const name []

private def report (label : String) (decl : Declaration) (names : List Name) : IO Unit := do
  let env ← mkEmptyEnvironment
  let before := names.map fun n => (env.find? n).isSome
  match env.addDeclCore 0 0 decl none with
  | .ok next =>
    IO.println s!"DECLADD {label} true {before} {names.map (fun n => (next.find? n).isSome)}"
  | .error _ =>
    IO.println s!"DECLADD {label} false {before} {names.map (fun n => (env.find? n).isSome)}"

private def reportAfter (label : String) (setup : Declaration) (decl : Declaration) (name : Name) : IO Unit := do
  let env ← mkEmptyEnvironment
  let .ok env := env.addDeclCore 0 0 setup none | throw <| IO.userError "setup declaration failed"
  let before := (env.find? name).isSome
  match env.addDeclCore 0 0 decl none with
  | .ok next => IO.println s!"DECLADD {label} true [{before}] [{next.find? name |>.isSome}]"
  | .error _ => IO.println s!"DECLADD {label} false [{before}] [{env.find? name |>.isSome}]"

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  report "safe_self" (.defnDecl (mkDef `safeSelf .safe (selfValue `safeSelf))) [`safeSelf]
  report "unsafe_self" (.defnDecl (mkDef `unsafeSelf .unsafe (selfValue `unsafeSelf))) [`unsafeSelf]
  report "partial_self" (.defnDecl (mkDef `partialSelf .partial (selfValue `partialSelf))) [`partialSelf]
  report "partial_value" (.defnDecl (mkDef `partialValue .partial (.sort .zero))) [`partialValue]
  report "unsafe_opaque_self" (.opaqueDecl {
    name := `opaqueSelf, levelParams := [], type := declType, value := selfValue `opaqueSelf,
    isUnsafe := true, all := [`opaqueSelf] }) [`opaqueSelf]
  report "safe_opaque_value" (.opaqueDecl {
    name := `opaqueValue, levelParams := [], type := declType, value := .sort .zero,
    isUnsafe := false, all := [`opaqueValue] }) [`opaqueValue]
  report "unsafe_opaque_value" (.opaqueDecl {
    name := `unsafeOpaqueValue, levelParams := [], type := declType, value := .sort .zero,
    isUnsafe := true, all := [`unsafeOpaqueValue] }) [`unsafeOpaqueValue]
  report "mutual_empty" (.mutualDefnDecl []) []
  report "mutual_safe" (.mutualDefnDecl [mkDef `safeMember .safe (.sort .zero)]) [`safeMember]
  report "mutual_unsafe_pair" (.mutualDefnDecl [
    mkDef `mutualLeft .unsafe (selfValue `mutualRight) [`bogus],
    mkDef `mutualRight .unsafe (selfValue `mutualLeft) []
  ]) [`mutualLeft, `mutualRight]
  report "mutual_partial_self" (.mutualDefnDecl [
    mkDef `partialMember .partial (selfValue `partialMember)
  ]) [`partialMember]
  report "mutual_partial_pair" (.mutualDefnDecl [
    mkDef `partialLeft .partial (selfValue `partialRight) [`wrongGroup],
    mkDef `partialRight .partial (selfValue `partialLeft) []
  ]) [`partialLeft, `partialRight]
  report "mutual_mixed" (.mutualDefnDecl [
    mkDef `mixedUnsafe .unsafe (.sort .zero),
    mkDef `mixedPartial .partial (.sort .zero)
  ]) [`mixedUnsafe, `mixedPartial]
  report "mutual_duplicate" (.mutualDefnDecl [
    mkDef `duplicateMember .unsafe (.sort .zero),
    mkDef `duplicateMember .partial (.sort .zero)
  ]) [`duplicateMember]
  report "mutual_levels_mismatch" (.mutualDefnDecl [
    mkDef `levelLeft .unsafe (.sort .zero),
    { name := `levelRight, levelParams := [`u], type := declType, value := .sort .zero,
      hints := .opaque, safety := .unsafe, all := [`levelRight] }
  ]) [`levelLeft, `levelRight]
  report "mutual_bad_body" (.mutualDefnDecl [
    mkDef `goodBeforeFailure .unsafe (.sort .zero),
    { name := `badBodyMember, levelParams := [], type := .sort .zero, value := .sort .zero,
      hints := .opaque, safety := .unsafe, all := [`badBodyMember] }
  ]) [`goodBeforeFailure, `badBodyMember]
  report "bad_all_single" (.defnDecl (mkDef `badAll .unsafe (.sort .zero) [`notBadAll])) [`badAll]
  let unsafeAxiom : Declaration := .axiomDecl {
    name := `unsafeSource, levelParams := [], type := declType, isUnsafe := true
  }
  reportAfter "safe_uses_unsafe_axiom" unsafeAxiom
    (.defnDecl (mkDef `safeUseUnsafe .safe (selfValue `unsafeSource))) `safeUseUnsafe
  reportAfter "unsafe_uses_unsafe_axiom" unsafeAxiom
    (.defnDecl (mkDef `unsafeUseUnsafe .unsafe (selfValue `unsafeSource))) `unsafeUseUnsafe
  reportAfter "partial_uses_unsafe_axiom" unsafeAxiom
    (.defnDecl (mkDef `partialUseUnsafe .partial (selfValue `unsafeSource))) `partialUseUnsafe
  let unsafeOpaque : Declaration := .opaqueDecl {
    name := `opaqueUseUnsafe, levelParams := [], type := declType,
    value := selfValue `unsafeSource, isUnsafe := true
  }
  reportAfter "unsafe_opaque_uses_unsafe_axiom" unsafeAxiom unsafeOpaque `opaqueUseUnsafe
  let partialSource : Declaration := .mutualDefnDecl [mkDef `partialSource .partial (.sort .zero)]
  reportAfter "safe_uses_partial" partialSource
    (.defnDecl (mkDef `safeUsePartial .safe (selfValue `partialSource))) `safeUsePartial
  reportAfter "partial_uses_partial" partialSource
    (.defnDecl (mkDef `partialUsePartial .partial (selfValue `partialSource))) `partialUsePartial
  reportAfter "unsafe_uses_partial" partialSource
    (.defnDecl (mkDef `unsafeUsePartial .unsafe (selfValue `partialSource))) `unsafeUsePartial
