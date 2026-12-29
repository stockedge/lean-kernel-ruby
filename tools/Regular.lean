import Lean.CoreM
open Lean
def passNat (x : Nat) := x
def ignoreNat (_ : Nat) := 0
structure ProbeWrap where
  x : Nat
def boxA (n : Nat) : ProbeWrap := ⟨n⟩
def boxB (n : Nat) : ProbeWrap := ⟨n⟩

private def tower (f : Name) (count : Nat) (base : Expr) : Expr :=
  (List.range count).foldl (fun t _ => mkProj ``ProbeWrap 0 (mkApp (mkConst f) t)) base

#eval show CoreM Unit from do
  let env ← getEnv
  for count in [16, 1024, 2048, 4096] do
    let result := Kernel.isDefEq env {} (tower ``boxA count (mkRawNatLit 0))
      (tower ``boxB count (mkConst ``Nat.zero))
    let answer := match result with
      | .ok b => toString b
      | .error .deepRecursion => "depth"
      | .error _ => "other"
    IO.println s!"PROJ {count} {answer}"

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
