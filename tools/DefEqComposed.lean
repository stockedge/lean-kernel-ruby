import Lean.CoreM
open Lean

private def add (env : Environment) (decl : Declaration) :=
  env.addDeclCore 0 10000 decl none

private def ax (name : Name) (type : Expr) : Declaration :=
  .axiomDecl ⟨⟨name, [], type⟩, false⟩

private def defn (name : Name) (type value : Expr) (hints : ReducibilityHints) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }

private def report (env : Environment) (label : String) (a b : Expr) (expected := true) : CoreM Unit := do
  let typeA ← ofExceptKernelException (Kernel.check env {} a)
  let typeB ← ofExceptKernelException (Kernel.check env {} b)
  unless (← ofExceptKernelException (Kernel.isDefEq env {} typeA typeB)) do
    throwError "fixture type mismatch at {label}"
  let answer ← ofExceptKernelException (Kernel.isDefEq env {} a b)
  unless answer == expected do throwError "unexpected result at {label}: {answer}"
  IO.println s!"COMPOSED {label} {answer}"

#eval show CoreM Unit from do
  let mut env ← getEnv
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let one := mkApp (mkConst ``Nat.succ) zero
  let eqTy := fun value => mkApp3 (mkConst ``Eq [Level.succ .zero]) nat value value
  let predicate := mkLambda `n .default nat (eqTy (mkBVar 0))
  let subtype := mkApp2 (mkConst ``Subtype [Level.succ .zero]) nat predicate
  let ctor := mkConst ``Subtype.mk [Level.succ .zero]
  let mk := fun value proof => mkApp4 ctor nat predicate value proof
  for (name, type) in [(`compoundProofA, eqTy zero), (`compoundProofB, eqTy zero),
                       (`compoundProofC, eqTy one)] do
    let .ok next := add env (ax name type) | throwError "invalid proof fixture {name}"
    env := next
  let pA := mkConst `compoundProofA
  let pB := mkConst `compoundProofB
  let pC := mkConst `compoundProofC
  let low := mk zero pA
  let same := mk zero pB
  let different := mk one pC
  for (name, value, hint) in [
      (`compoundLow, low, .regular 1), (`compoundSame, same, .regular 7),
      (`compoundDiff, different, .regular 7), (`compoundAbbrev, same, .abbrev),
      (`compoundOpaque, low, .opaque)] do
    match add env (defn name subtype value hint) with
    | .ok next => env := next
    | .error error =>
      let options ← getOptions
      throwError m!"invalid definition fixture {name}: {error.toMessageData options}"
  let values : Array (Name × Bool) := #[
    (`compoundLow, true), (`compoundSame, true), (`compoundDiff, false),
    (`compoundAbbrev, true), (`compoundOpaque, true)]
  let metadata := ({} : MData).insert `compound (.ofNat 11)
  for seed in [:20] do
    let (leftName, leftValue) := values[seed % values.size]!
    let (rightName, rightValue) := values[(seed * 2 + 2) % values.size]!
    let left := if seed % 2 == 0 then mkMData metadata (mkConst leftName) else mkConst leftName
    let right := if seed % 3 == 0 then mkMData metadata (mkConst rightName) else mkConst rightName
    report env s!"generated-{seed}" left right (leftValue == rightValue)
    let witness := mkConst leftName
    let rebuilt := mk (mkProj ``Subtype 0 witness) (mkProj ``Subtype 1 witness)
    let subject := if seed % 2 == 0 then mkMData metadata witness else witness
    let eta := if seed % 4 == 0 then mkMData metadata rebuilt else rebuilt
    report env s!"eta-{seed}" subject eta
    let projected := mkProj ``Subtype 0 witness
    report env s!"dependent-projection-{seed}" projected (if leftValue then zero else one)
    let proofProjection := mkProj ``Subtype 1 witness
    let targetProof := if leftValue then (if seed % 2 == 0 then pA else pB) else pC
    report env s!"proof-projection-{seed}" proofProjection targetProof
    let ctorA := mk zero pA
    let ctorB := mk zero pB
    report env s!"metadata-proof-{seed}"
      (mkMData metadata ctorA) (mkMData (({} : MData).insert `other (.ofBool true)) ctorB)
