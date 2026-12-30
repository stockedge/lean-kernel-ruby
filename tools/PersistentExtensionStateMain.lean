import Lean
import PersistentExtensionState
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← mkEmptyEnvironment
  let imported ← stateProbe.addImportedFn #[#[3, 5]] { env, opts := {} }
  let importedEnv := stateProbe.setState env imported
  let changed := stateProbe.addEntry importedEnv 7
  let (importedTotal, importedLocal) := imported
  let (total, locals) := stateProbe.getState changed
  let exported := stateProbe.exportEntriesFn changed (stateProbe.getState changed)
  IO.println <| (toJson #[importedTotal, importedLocal.size, total, locals.size,
    exported.exported.size, exported.exported[0]!, exported.server.size,
    exported.server[0]!, exported.private.size, exported.private[0]!]).compress
