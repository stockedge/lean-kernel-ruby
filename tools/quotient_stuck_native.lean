import Lean
open Lean

@[extern "lean_ruby_stuck_code"]
opaque nativeStuckCode
    (kind : UInt8)
    (env : @& Kernel.Environment)
    (term : @& Expr)
    (expectedMajor : @& Expr)
    (sentinel : @& Expr) : UInt8

@[extern "lean_ruby_quot_whnf_equal"]
opaque nativeQuotWhnfEqual
    (env : @& Kernel.Environment) (term : @& Expr) (expected : @& Expr) : UInt8

@[extern "lean_ruby_nat_major_shape"]
opaque nativeNatMajorShape (env : @& Kernel.Environment) (term : @& Expr) : UInt8

private def member (name : Name) (type value : Expr) : DefinitionVal :=
  { name, levelParams := [], type, value, safety := .safe, hints := .regular 1 }

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let kenv := env.toKernelEnv
  let bare ← mkEmptyEnvironment
  let nat := mkConst ``Nat
  let z := mkConst ``Nat.zero
  let relation := mkLambda `x .default nat (mkLambda `y .default nat (mkConst ``True))
  let quotientTy := mkApp2 (mkConst ``Quot [.one]) nat relation
  let mkHead := mkConst ``Quot.mk [.one]
  let mk := mkApp3 mkHead nat relation z
  let alias := member `QuotStuckAlias quotientTy mk
  let .ok aliasEnv := kenv.addDeclCore 0 1000 (.defnDecl alias) none
    | throw <| IO.userError "could not add quotient alias"
  let natAlias := member `majorAlias nat (mkApp (mkConst ``Nat.succ) z)
  let .ok inductiveAliasEnv := aliasEnv.addDeclCore 0 1000 (.defnDecl natAlias) none
    | throw <| IO.userError "could not add Nat alias"
  let trueType := mkConst ``True
  let proofAlias := member `proofAlias trueType (mkConst ``True.intro)
  let .ok proofAliasEnv := kenv.addDeclCore 0 1000 (.defnDecl proofAlias) none
    | throw <| IO.userError "could not add proof alias"
  let f := mkLambda `x .default nat (mkBVar 0)
  let liftBase := mkAppN (mkConst ``Quot.lift [.one, .one]) #[nat, relation, nat, f, z]
  let indBase := mkAppN (mkConst ``Quot.ind [.one]) #[nat, relation, f, f]
  let sentinel := mkConst `Probe.sentinel
  let qCases : Array (String × Kernel.Environment × Expr × Expr × Expr) := #[
    ("lift", kenv, mkApp liftBase mk, mk, sentinel),
    ("lift-extra", kenv, mkApp2 liftBase mk z, mk, sentinel),
    ("lift-let", kenv, mkApp liftBase (mkLet `q quotientTy mk (mkBVar 0)), mk, sentinel),
    ("lift-mdata", kenv, mkApp liftBase (mkMData {} mk), mk, sentinel),
    ("lift-alias", aliasEnv, mkApp liftBase (mkConst `QuotStuckAlias), mk, sentinel),
    ("ind", kenv, mkApp indBase mk, mk, sentinel),
    ("ind-extra", kenv, mkApp2 indBase mk z, mk, sentinel),
    ("ind-let", kenv, mkApp indBase (mkLet `q quotientTy mk (mkBVar 0)), mk, sentinel),
    ("ind-mdata", kenv, mkApp indBase (mkMData {} mk), mk, sentinel),
    ("missing", kenv, liftBase, mk, sentinel),
    ("callback-nil", kenv, mkApp liftBase mk, z, sentinel),
    ("uninitialized", bare.toKernelEnv, mkApp liftBase mk, mk, sentinel),
    ("non-rec", kenv, mkApp (mkConst ``Nat.succ) z, mk, sentinel)
  ]
  for (label, currentEnv, term, expected, sentinel) in qCases do
    IO.println s!"STUCK Q {label} {nativeStuckCode 0 currentEnv term expected sentinel}"
  let natRec := mkConst ``Nat.rec [.one]
  let natMotive := mkLambda `n .default nat nat
  let natStep := mkLambda `n .default nat (mkLambda `ih .default nat z)
  let natPrefix := mkAppN natRec #[natMotive, z, natStep]
  let fvar := mkFVar ⟨`x⟩
  let trueRec := mkConst ``True.rec [.one]
  let trueMotive := mkLambda `h .default trueType nat
  let trueRecTerm := mkAppN trueRec #[trueMotive, z, mkConst `proofAlias]
  let iCases : Array (String × Kernel.Environment × Expr × Expr) := #[
    ("ctor", kenv, mkApp natPrefix z, z),
    ("alias", inductiveAliasEnv, mkApp natPrefix (mkConst `majorAlias), mkRawNatLit 1),
    ("extra", kenv, mkAppN natPrefix #[z, mkConst ``Nat.succ, z], z),
    ("missing", kenv, natPrefix, z),
    ("nonrec", kenv, mkAppN (mkConst ``Nat.add) #[z, z], z),
    ("local", kenv, mkApp natPrefix fvar, fvar),
    ("k", proofAliasEnv, trueRecTerm, mkConst ``True.intro)
  ]
  for (label, currentEnv, term, expected) in iCases do
    IO.println s!"STUCK I {label} {nativeStuckCode 1 currentEnv term expected sentinel}"
  let whnfCases : Array (String × Kernel.Environment × Expr × Expr) := #[
    ("lift", kenv, mkApp liftBase mk, z),
    ("lift-extra", kenv, mkApp2 liftBase mk z, mkApp z z),
    ("lift-missing", kenv, liftBase, liftBase),
    ("mk-under", kenv, mkApp (mkConst ``Quot.mk [.one]) nat, mkApp (mkConst ``Quot.mk [.one]) nat),
    ("mk-over", kenv, mkApp mk z, mkApp mk z),
    ("ind", kenv, mkApp indBase mk, z),
    ("ind-extra", kenv, mkApp2 indBase mk z, mkApp z z),
    ("ind-mdata", kenv, mkApp indBase (mkMData {} mk), z),
    ("lift-let", kenv, mkApp liftBase (mkLet `q quotientTy mk (mkBVar 0)), z),
    ("lift-mk-under", kenv, mkApp liftBase (mkApp2 mkHead nat relation), mkApp liftBase (mkApp2 mkHead nat relation)),
    ("lift-mk-over", kenv, mkApp liftBase (mkApp mk z), mkApp liftBase (mkApp mk z)),
    ("lift-alias", aliasEnv, mkApp liftBase (mkConst `QuotStuckAlias), z),
    ("uninitialized", bare.toKernelEnv, mkApp liftBase mk, mkApp liftBase mk)
  ]
  for (label, currentEnv, term, expected) in whnfCases do
    IO.println s!"QWHNF {label} {nativeQuotWhnfEqual currentEnv term expected}"
  IO.println s!"IMAJOR I alias_literal {nativeStuckCode 1 inductiveAliasEnv (mkApp natPrefix (mkConst `majorAlias)) (mkRawNatLit 1) sentinel}"
  IO.println s!"IMAJOR I alias_constructor {nativeStuckCode 1 inductiveAliasEnv (mkApp natPrefix (mkConst `majorAlias)) (mkApp (mkConst ``Nat.succ) z) sentinel}"
  IO.println s!"IMAJOR I shape {nativeNatMajorShape inductiveAliasEnv (mkConst `majorAlias)}"
