module
import all Lean.Shell
import Lean.CoreM
open Lean

public def main : IO Unit := do
  let env ← mkEmptyEnvironment
  let hole := mkMVar ⟨`hole⟩
  let lam := mkLambda `x .default (mkSort .zero) (mkBVar 0)
  let prop := mkSort .zero
  let terms := [("hole", hole), ("annotated", mkMData {} hole),
    ("sort", prop), ("pi", mkForall `x .default prop prop),
    ("bound", mkBVar 0), ("free", mkFVar ⟨`x⟩),
    ("nat", .lit (.natVal 3)), ("ofNat", mkNatLit 3), ("string", mkStrLit "abc"),
    ("lambda", lam), ("beta", mkApp lam hole), ("const", mkConst `Unknown),
    ("let", mkLet `x prop hole (mkBVar 0)), ("projection", mkProj `Box 0 hole)]
  for (name, term) in terms do
    -- β 簡約で先に予算を消費する。測定対象の式はここで評価しない。
    let _ ← IO.ofExcept ((Kernel.whnf env {} (mkApp lam hole)).mapError fun _ => "warmup")
    Lean.Internal.setMaxHeartbeat 1
    let result := match Kernel.whnf env {} term with
      | .ok e => if e == term.consumeMData then "same" else "changed"
      | .error .deterministicTimeout => "timeout"
      | .error _ => "other"
    Lean.Internal.setMaxHeartbeat 0
    IO.println s!"{name} {result}"
