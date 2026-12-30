import Lean
open Lean

@[extern "lean_trace_native_emit"]
opaque nativeEmit (env : @& Environment) (cls : @& Name) (enabled : Bool) (mode : UInt8) : UInt64

@[extern "lean_trace_native_nested"]
opaque nativeNested (env : @& Environment) (cls : @& Name) : UInt64

private def emit (env : Environment) (label : String) (cls : Name) (enabled : Bool) (mode : UInt8) : IO Unit := do
  IO.println s!"TRACE_NATIVE {label} {(nativeEmit env cls enabled mode).toNat}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let cls := `Trace.demo
  emit env "disabled" cls false 0
  emit env "enabled" cls true 0
  emit env "disabled-throws" cls false 1
  emit env "enabled-throws" cls true 1
  IO.println s!"TRACE_NATIVE nested {(nativeNested env cls).toNat}"
