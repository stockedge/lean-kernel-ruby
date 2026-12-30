import Lean
open Lean

initialize registerStructuredTraceProbe : Unit ← do
  let parent := Name.str .anonymous "quoted.parent"
  let child := Name.str parent "child"
  let numericChild := Name.num parent 7
  registerTraceClass child (inherited := true)
  registerTraceClass numericChild (inherited := true)

@[extern "lean_trace_native_emit"]
opaque nativeEmit (env : @& Environment) (cls : @& Name) (enabled : Bool) (mode : UInt8) : UInt64

@[extern "lean_trace_native_nested"]
opaque nativeNested (env : @& Environment) (cls : @& Name) : UInt64
@[extern "lean_trace_native_inherited"]
opaque nativeInherited (env : @& Environment) (cls parent : @& Name) : UInt64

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
  emit env "quoted-name" (Name.str .anonymous "quoted.class") true 0
  emit env "numeric-name" (Name.num (Name.str .anonymous "numeric") 7) true 0
  let inheritedParent := Name.str .anonymous "quoted.parent"
  let inheritedChild := Name.str inheritedParent "child"
  IO.println s!"TRACE_NATIVE structured-inherited {(nativeInherited env inheritedChild inheritedParent).toNat}"
  let numericChild := Name.num inheritedParent 7
  IO.println s!"TRACE_NATIVE numeric-does-not-inherit {(nativeInherited env numericChild inheritedParent).toNat}"
  IO.println s!"TRACE_NATIVE nested {(nativeNested env cls).toNat}"
