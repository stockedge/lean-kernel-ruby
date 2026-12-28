import Lean.CoreM
open Lean

structure Token (α : Type) where
axiom token : (α : Type) → Token α
structure Wrapped where
  val : Unit
axiom wrap : Unit → Wrapped
structure Counted where
  val : Nat
axiom count : Nat → Counted
structure Dep where
  α : Type
  val : α
axiom dep : (α : Type) → α → Dep

private def compare (env : Environment) (label : String) (a b : Expr) : IO Unit := do
  let result := match Kernel.isDefEq env {} a b with
    | .ok v => toString v
    | .error _ => "error"
  IO.println s!"DEFEQ {label} {result} {Kernel.isDefEqGuarded env {} a b}"

#eval show CoreM Unit from do
  let base ← mkEmptyEnvironment
  let full ← getEnv
  for (label, env) in [("bare", base), ("full", full)] do
    let x := mkConst `Absent
    let u := Level.param `u
    let id := mkConst ``eagerReduce [u]
    let identity := mkLambda `α .implicit (mkSort u) (mkLambda `x .default (mkBVar 0) (mkBVar 0))
    let zero := mkRawNatLit 0
    for (kind, a, b) in [("same", x, x), ("unknown", x, zero), ("reverse", zero, x),
        ("natural", zero, mkRawNatLit 1), ("strings", mkStrLit "a", mkStrLit "b"),
        ("mixed", mkStrLit "a", zero), ("level", id, identity), ("constructor", zero, mkConst ``Nat.zero)] do
      compare env s!"{label}.{kind}" a b
  for (ctor, fn) in [(``Token.mk, ``token), (``Wrapped.mk, ``wrap), (``Counted.mk, ``count), (``Dep.mk, ``dep)] do
    compare full s!"{ctor}" (mkConst ctor) (mkConst fn)
    compare full s!"{ctor}.reverse" (mkConst fn) (mkConst ctor)
  for ty in [``Unit, ``Nat] do
    compare full s!"Dep.{ty}" (mkApp (mkConst ``Dep.mk) (mkConst ty)) (mkApp (mkConst ``dep) (mkConst ty))
