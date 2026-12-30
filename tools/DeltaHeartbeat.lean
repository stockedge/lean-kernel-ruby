import Lean.CoreM
open Lean

private def defn (name : Name) (ty value : Expr) (safety : DefinitionSafety) : DefinitionVal :=
  { name, levelParams := [], type := ty, value, safety, hints := .regular 1 }

private def status : Except Kernel.Exception Environment → String
  | .ok _ => "ok"
  | .error .deterministicTimeout => "deterministicTimeout"
  | .error .deepRecursion => "deepRecursion"
  | .error _ => "other"

private def finiteCase (env : Environment) : CoreM String := do
  IO.setNumHeartbeats 0
  let alias := defn `DeltaProbe.alias (mkSort .one) (mkConst ``Nat) .partial
  match env.addDeclCore 500 0 (.mutualDefnDecl [alias]) none with
  | .error e => pure s!"DELTA finite-register {status (.error e)}"
  | .ok e =>
    let use := defn `DeltaProbe.aliasUse (mkConst `DeltaProbe.alias) (mkConst ``Nat.zero) .partial
    pure s!"DELTA finite {status (e.addDeclCore 500 0 (.mutualDefnDecl [use]) none)}"

private def partialCase (env : Environment) : CoreM String := do
  IO.setNumHeartbeats 0
  let loop := defn `DeltaProbe.loop (mkSort .one) (mkConst `DeltaProbe.loop) .partial
  match env.addDeclCore 500 0 (.mutualDefnDecl [loop]) none with
  | .error e => pure s!"DELTA partial-register {status (.error e)}"
  | .ok e =>
    let use := defn `DeltaProbe.use (mkConst `DeltaProbe.loop) (mkConst ``Nat.zero) .partial
    pure s!"DELTA partial-register ok\nDELTA partial-cycle {status (e.addDeclCore 500 0 (.mutualDefnDecl [use]) none)}"

private def unsafeCase (env : Environment) : CoreM String := do
  IO.setNumHeartbeats 0
  let loop := defn `DeltaProbe.unsafeLoop (mkSort .one) (mkConst `DeltaProbe.unsafeLoop) .unsafe
  match env.addDeclCore 500 0 (.mutualDefnDecl [loop]) none with
  | .error e => pure s!"DELTA unsafe-register {status (.error e)}"
  | .ok e =>
    let use := defn `DeltaProbe.unsafeUse (mkConst `DeltaProbe.unsafeLoop) (mkConst ``Nat.zero) .unsafe
    pure s!"DELTA unsafe-register ok\nDELTA unsafe-cycle {status (e.addDeclCore 500 0 (.mutualDefnDecl [use]) none)}"
#eval show CoreM Unit from do
  let env ← getEnv
  let ctx ← read
  let state ← get
  let finite ← IO.asTask ((finiteCase env).toIO' ctx state) .dedicated
  let partialTask ← IO.asTask ((partialCase env).toIO' ctx state) .dedicated
  let unsafeTask ← IO.asTask ((unsafeCase env).toIO' ctx state) .dedicated
  IO.println (match finite.get with | .ok r => r | .error _ => "DELTA finite taskError")
  IO.println (match partialTask.get with | .ok r => r | .error _ => "DELTA partial taskError")
  IO.println (match unsafeTask.get with | .ok r => r | .error _ => "DELTA unsafe taskError")
