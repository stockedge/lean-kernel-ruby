import Lean
open Lean

def majorAlias : Nat := Nat.succ Nat.zero
theorem proofAliasTrue : True := True.intro
opaque stuckNat : Nat
structure ProbeStruct where
  value : Nat
axiom probeStruct : ProbeStruct

#eval show CoreM Unit from do
  let env ← getEnv
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let natRec := mkConst ``Nat.rec [.one]
  let natMotive := mkLambda `n .default nat nat
  let natStep := mkLambda `n .default nat (mkLambda `ih .default nat zero)
  let natPrefix := mkAppN natRec #[natMotive, zero, natStep]
  let proofAlias := mkConst ``proofAliasTrue
  let trueMotive := mkLambda `h .default (mkConst ``True) nat
  let trueRec := mkAppN (mkConst ``True.rec [.one]) #[trueMotive, zero, proofAlias]
  let structMotive := mkLambda `s .default (mkConst ``ProbeStruct) nat
  let structMinor := mkLambda `value .default nat (mkBVar 0)
  let structRec := mkAppN (mkConst ``ProbeStruct.rec [.one]) #[structMotive, structMinor, mkConst ``probeStruct]
  let cases : Array (String × Expr × Expr) := #[
    ("ctor", mkApp natPrefix zero, zero),
    ("alias", mkApp natPrefix (mkConst ``majorAlias), zero),
    ("extra", mkAppN natPrefix #[zero, zero], mkApp zero zero),
    ("k", trueRec, zero),
    ("eta", structRec, mkProj ``ProbeStruct 0 (mkConst ``probeStruct)),
    ("major-projection", mkApp natPrefix (mkProj ``ProbeStruct 0
      (mkApp (mkConst ``ProbeStruct.mk) (mkRawNatLit 1))), zero),
    ("stuck-projection", mkApp natPrefix (mkProj ``ProbeStruct 0 (mkConst ``probeStruct)),
      mkApp natPrefix (mkProj ``ProbeStruct 0 (mkConst ``probeStruct))),
    ("stuck", mkApp natPrefix (mkConst ``stuckNat), mkApp natPrefix (mkConst ``stuckNat))
  ]
  for (label, term, expected) in cases do
    let actual ← ofExceptKernelException (Kernel.whnf env {} term)
    IO.println s!"IWHNF {label} {actual == expected}"
  let aliasActual ← ofExceptKernelException (Kernel.whnf env {} (mkConst ``majorAlias))
  IO.println s!"IMAJOR alias-literal {aliasActual == mkRawNatLit 1}"
  IO.println s!"IMAJOR alias-constructor {aliasActual == mkApp (mkConst ``Nat.succ) zero}"
  IO.println s!"IMAJOR alias-zero {aliasActual == zero}"
  IO.println s!"IMAJOR alias-self {aliasActual == mkConst ``majorAlias}"
  IO.println s!"IMAJOR alias-shape {repr aliasActual}"
