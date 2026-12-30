import Lean
open Lean

private def add (env : Kernel.Environment) (decl : Declaration) :=
  env.addDeclCore 1000000 1000 decl none

private def natPropEmpty : Declaration :=
  .inductDecl [] 0 [⟨`Nat, mkSort .zero, []⟩] false

private def natTwoConstructors : Declaration := Id.run do
  let n := mkConst `Nat
  return .inductDecl [] 0 [⟨`Nat, mkSort .one,
    [⟨`Nat.zero, n⟩, ⟨`Nat.succ, Expr.forallE `n n n BinderInfo.default⟩]⟩] false

private def boolOneConstructor : Declaration :=
  .inductDecl [] 0 [⟨`Bool, mkSort .one, [⟨`Bool.only, mkConst `Bool⟩]⟩] false

private def stringPropEmpty : Declaration :=
  .inductDecl [] 0 [⟨`String, mkSort .zero, []⟩] false

unsafe def main : IO Unit := do
  let baseEnv := (← mkEmptyEnvironment).toKernelEnv
  let recAx : Declaration := .axiomDecl ⟨⟨`Nat.rec, [], mkSort .zero⟩, false⟩
  let ctorAx : Declaration := .axiomDecl ⟨⟨`Nat.zero, [], mkSort .zero⟩, false⟩
  let .ok recEnv := add baseEnv recAx | throw (IO.userError "could not reserve recursor name")
  let .ok ctorEnv := add baseEnv ctorAx | throw (IO.userError "could not reserve constructor name")
  let cases : List (String × Kernel.Environment × Declaration) := [
    ("nat-empty-prop", baseEnv, natPropEmpty),
    ("nat-two-ctors", baseEnv, natTwoConstructors),
    ("bool-one-ctor", baseEnv, boolOneConstructor),
    ("string-empty-prop", baseEnv, stringPropEmpty),
    ("nat-rec-collision", recEnv, natPropEmpty),
    ("nat-ctor-control", ctorEnv, natPropEmpty),
    ("nat-ctor-collision", ctorEnv, natTwoConstructors)
  ]
  for (label, env, decl) in cases do
    IO.println s!"PRIMDECL {label} {(add env decl).isOk}"
