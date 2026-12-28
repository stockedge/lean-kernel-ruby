import Lean.CoreM
open Lean

opaque SampleO : Nat := 1
theorem SampleT : (0 : Nat) = 0 := rfl
def SampleD : Nat := 2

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
  for name in [``SampleO, ``SampleT, ``SampleD, ``Nat, ``Nat.succ, ``Nat.rec, ``Quot, ``Quot.sound] do
    let c ← getConstInfo name
    IO.println s!"INFO {name} {kind c} {c.levelParams.length} {c.value?.isSome} {(c.value? true).isSome}"
