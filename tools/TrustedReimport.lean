import Lean

open Lean

namespace EnvAddReplay

structure Pair where
  left : Nat
  right : Nat

axiom neutralPair : Pair

def pairFirst (p : Pair) : Nat :=
  match p with
  | .mk left _ => left

def pairCtorFirst : Nat := (Pair.mk 7 8).left

inductive Ix : Nat → Type
  | zero : Ix 0
  | step (n : Nat) : Ix n → Ix (Nat.succ n)

def ixDepth : {n : Nat} → Ix n → Nat
  | _, .zero => 0
  | _, .step _ child => Nat.succ (ixDepth child)

def ixResult : Nat := ixDepth (.step 0 .zero)

def quotientLift (q : Quot (fun a b : Nat => a = b)) : Nat :=
  Quot.lift (fun n => n) (by intro a b h; exact h) q

def quotientResult : Nat := quotientLift (Quot.mk _ 7)

end EnvAddReplay

def main : IO Unit := pure ()

#eval show CoreM Unit from do
  let source ← getEnv
  let base ← importModules #[{ module := `Lean }] {}
  let constants := source.constants.toList.filter (fun (name, _) =>
    name.toString.startsWith "EnvAddReplay.")
  let map := constants.foldl (fun map (name, info) => map.insert name info) ({} : Std.HashMap Name ConstantInfo)
  let replayed ← base.toKernelEnv.replay map
  let pair := Kernel.whnf (Environment.ofKernelEnv replayed) {} (mkApp (mkConst ``EnvAddReplay.pairFirst) (mkConst ``EnvAddReplay.neutralPair))
  let projected := Kernel.whnf (Environment.ofKernelEnv replayed) {} (mkConst ``EnvAddReplay.pairCtorFirst)
  let expectedPair := mkProj ``EnvAddReplay.Pair 0 (mkConst ``EnvAddReplay.neutralPair)
  let indexed := Kernel.whnf (Environment.ofKernelEnv replayed) {} (mkConst ``EnvAddReplay.ixResult)
  let quotient := Kernel.whnf (Environment.ofKernelEnv replayed) {} (mkConst ``EnvAddReplay.quotientResult)
  IO.println s!"TRUSTEDREPLAY pair-eta {pair.toOption == some expectedPair}"
  IO.println s!"TRUSTEDREPLAY pair-projection {projected.toOption == some (mkRawNatLit 7)}"
  IO.println s!"TRUSTEDREPLAY indexed-rec {indexed.toOption == some (mkRawNatLit 1)}"
  IO.println s!"TRUSTEDREPLAY quotient-lift {quotient.toOption == some (mkRawNatLit 7)}"
