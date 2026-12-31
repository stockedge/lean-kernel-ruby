import Lean

inductive ApiBit where
  | off
  | on

structure ApiBox where
  value : Nat

structure ApiPair where
  left : Nat
  right : Nat

def apiNatAlias : Nat := Nat.zero
def apiOnAlias : ApiBit := ApiBit.on
def apiBoxAlias : ApiBox := ⟨5⟩
def apiBoxAlias2 : ApiBox := ⟨5⟩
def apiPairAlias : ApiPair := ⟨0, 1⟩
def apiIdNat (x : Nat) : Nat := x

universe u
def apiUniverseSort : Sort (u + 1) := Sort u
