import Lean.CoreM
open Lean
def passNat (x : Nat) := x
def ignoreNat (_ : Nat) := 0
#eval show CoreM Unit from do
  let env ← getEnv
  for f in [``passNat, ``ignoreNat] do
    for count in [16, 256, 512, 1024] do
      let wrap := fun (base : Expr) => (List.range count).foldl (fun t _ => mkApp (mkConst f) t) base
      for (label, rhs) in [("same", mkConst ``Nat.zero), ("different", mkRawNatLit 1)] do
        let result := Kernel.isDefEq env {} (wrap (mkRawNatLit 0)) (wrap rhs)
        let answer := match result with
          | .ok b => toString b
          | .error .deepRecursion => "depth"
          | .error _ => "other"
        IO.println s!"CALL {f} {count} {label} {answer}"
