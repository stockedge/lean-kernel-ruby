import Lean
open Lean

@[extern "lean_ruby_set_max_memory"]
opaque setNativeMaxMemory (bytes : USize) : BaseIO Unit

private def tagged : Nat → Expr → Expr
  | 0, term => term
  | n + 1, term => tagged n (mkMData {} term)

private def memoryVerdict (env : Kernel.Environment) (name : Name) (depth : Nat) : IO String := do
  setNativeMaxMemory 1048576
  let decl := Declaration.axiomDecl ⟨⟨name, [], tagged depth (mkSort .zero)⟩, false⟩
  let result := env.addDeclCore 0 0 decl none
  setNativeMaxMemory 0
  return match result with
    | .ok _ => "ok"
    | .error .excessiveMemory => "memory"
    | .error _ => "other"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let kenv := env.toKernelEnv
  let under ← memoryVerdict kenv `MemoryUnder 2
  let over ← memoryVerdict kenv `MemoryOver 300
  IO.println s!"MEMCHECK under {under}"
  IO.println s!"MEMCHECK over {over}"
