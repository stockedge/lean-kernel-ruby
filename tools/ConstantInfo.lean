import Lean.CoreM
open Lean

opaque SampleO : Nat := 1
theorem SampleT : (0 : Nat) = 0 := rfl
def SampleD : Nat := 2
unsafe def SampleUnsafe : Nat := 3

inductive Fan where
  | mk (children : Nat → Fan)

mutual
  inductive LeftBox where
    | mk (x : Nat)
  inductive RightBox where
    | mk
end

example (x : LeftBox) : LeftBox.mk (match x with | .mk n => n) = x := rfl
example (x y : RightBox) : x = y := rfl

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

#eval show CoreM Unit from do
  for name in [``SampleO, ``SampleT] do
    let result ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkConst name))
    IO.println s!"HEAD {name} {result.getAppFn.constName?.getD .anonymous}"
  for name in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
    let .quotInfo q ← getConstInfo name | throwError "expected quotient"
    let tag := match q.kind with
      | .type => "type"
      | .ctor => "ctor"
      | .lift => "lift"
      | .ind => "ind"
    IO.println s!"QUOTKIND {name} {tag}"
  for name in [``SampleO, ``SampleT, ``SampleD, ``SampleUnsafe,
               ``Nat, ``Nat.succ, ``Nat.rec, ``Quot, ``Quot.sound] do
    let c ← getConstInfo name
    IO.println s!"INFO {name} {kind c} {c.levelParams.length} {c.value?.isSome} {(c.value? true).isSome}"
    let isOpaque := match c with | .opaqueInfo _ => true | _ => false
    let isRecursor := match c with | .recInfo _ => true | _ => false
    let isQuotient := match c with | .quotInfo _ => true | _ => false
    let cppHasValue := c.isDefinition || c.isTheorem
    let cppHasValueOpaque := cppHasValue || isOpaque
    IO.println s!"ACCESS {name} {c.isUnsafe} {c.isDefinition} {c.isAxiom} {c.isTheorem} {isOpaque} {c.isInductive} {c.isCtor} {isRecursor} {isQuotient} {c.isPartial} {c.numLevelParams} {cppHasValue} {cppHasValueOpaque} {c.hasValue} {c.hasValue (allowOpaque := true)}"
  for name in [``Nat, ``List, ``Eq, ``Fan, ``LeftBox, ``RightBox] do
    let .inductInfo i ← getConstInfo name | throwError "expected inductive"
    IO.println s!"META {name} {i.numParams} {i.numIndices} {i.numNested} {i.isRec} {i.isReflexive} {i.all} {i.ctors}"
    for ctor in i.ctors do
      let .ctorInfo c ← getConstInfo ctor | throwError "expected constructor"
      IO.println s!"META {ctor} {c.induct} {c.cidx} {c.numParams} {c.numFields}"
    let recName := name ++ `rec
    let .recInfo r ← getConstInfo recName | throwError "expected recursor"
    IO.println s!"META {recName} {r.numParams} {r.numIndices} {r.numMotives} {r.numMinors} {r.k} {r.all}"
    IO.println s!"MAJOR {recName} {r.getMajorIdx} {r.getMajorInduct}"
    for rule in r.rules do
      let levels := r.levelParams.map fun _ => Level.one
      let rhs := rule.rhs.instantiateLevelParams r.levelParams levels
      let row := Json.arr #[toJson (exportName recName), toJson (exportName rule.ctor),
        toJson rule.nfields, encodeTerm rhs]
      IO.println ("RULE " ++ row.compress)
