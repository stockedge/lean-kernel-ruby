import Lean

open Lean

def safeLocal : Nat := 0
opaque opaqueLocal : Nat := 0
unsafe def unsafeLocal : Nat := 0
partial def partialLocal (n : Nat) : Nat := partialLocal n
theorem proofLocal : True := True.intro
private def privateLocal : Nat := 0
axiom axiomLocal : Nat

run_elab do
  let env ← getEnv
  let privateName := env.constants.toList.map (·.1) |>.find? (fun n => n.toString.endsWith "privateLocal")
  logInfo m!"KENV ctor Nat.zero={env.isConstructor `Nat.zero} Nat.succ={env.isConstructor `Nat.succ} Nat.add={env.isConstructor `Nat.add} missing={env.isConstructor `missing}"
  logInfo m!"KENV safe Nat.add={env.isSafeDefinition `Nat.add} Nat.zero={env.isSafeDefinition `Nat.zero} Nat.rec={env.isSafeDefinition `Nat.rec} safeLocal={env.isSafeDefinition `safeLocal} opaqueLocal={env.isSafeDefinition `opaqueLocal} unsafeLocal={env.isSafeDefinition `unsafeLocal} partialLocal={env.isSafeDefinition `partialLocal} proofLocal={env.isSafeDefinition `proofLocal} axiomLocal={env.isSafeDefinition `axiomLocal} privateRaw={env.isSafeDefinition `privateLocal} missing={env.isSafeDefinition `missing}"
  logInfo m!"KENV private privateInternal={privateName.map (fun n => s!"{n}:{env.isSafeDefinition n}") |>.getD "missing"}"
