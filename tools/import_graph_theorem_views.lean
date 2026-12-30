import Lean

open Lean

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let roots : Array Import := #[
    { module := `Init.Data.Array.GetLit, isExported := true },
    { module := `Init.Data.List.TakeDrop, isExported := false }
  ]
  let env ← importModules roots {} (level := .exported)
  let name := `List.drop.eq_def
  let some internal := env.find? name | throw <| IO.userError "missing imported internal theorem"
  let some published := (env.setExporting true).find? name | throw <| IO.userError "missing imported public theorem"
  let typeEq := internal.type == published.type
  let proofEq := internal.value? (allowOpaque := true) == published.value? (allowOpaque := true)
  IO.println s!"IGVIEW internal={internal.levelParams} public={published.levelParams} typeEq={typeEq} proofEq={proofEq}"
