import Lean
open Lean

initialize stateProbe : PersistentEnvExtension Nat Nat (Nat × Array Nat) ←
  registerPersistentEnvExtension {
    name := `MiniLean.PersistentStateProbeV1
    mkInitial := pure (0, #[])
    addImportedFn := fun modules => pure (modules.flatten.foldl Nat.add 0, #[])
    addEntryFn := fun (total, locals) value => (total + value, locals.push value)
    exportEntriesFnEx := fun _ (total, locals) => ⟨#[total], #[total], locals⟩
  }
