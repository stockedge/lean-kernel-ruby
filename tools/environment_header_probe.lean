import Lean

open Lean

run_elab do
  let env ← getEnv
  let empty ← mkEmptyEnvironment
  logInfo m!"EHEAD main={env.mainModule}"
  logInfo m!"EHEAD count={env.header.moduleNames.size}"
  logInfo m!"EHEAD empty={empty.mainModule}"
  for name in env.header.moduleNames do
    logInfo m!"EHEAD idx {name} {env.getModuleIdx? name}"
  let changed := env.setMainModule `RubyKernelHeaderProbe
  logInfo m!"EHEAD set changed={changed.mainModule} original={env.mainModule} missing={env.getModuleIdx? `DefinitelyMissingModule}"
