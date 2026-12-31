import Lean
open Lean

private def matchesError (env : Environment) (term : Expr) (expected : String) (payload : Expr) : Bool :=
  match Kernel.check env {} term with
  | .error (.funExpected _ _ expr) => expected == "fun" && expr == payload
  | .error (.typeExpected _ _ expr) => expected == "type" && expr == payload
  | .error (.unknownConstant _ name) => expected == "unknown" && name == `Absent
  | .error (.invalidProj _ _ expr) => expected == "projection" && expr == payload
  | _ => false

private def report (env : Environment) (label : String) (term : Expr) (expected : String) (payload : Expr) : IO Unit :=
  IO.println s!"CHECKDIAG {label} {matchesError env term expected payload}"

#eval show CoreM Unit from do
  let env ← getEnv
  let zero := mkRawNatLit 0
  let missing := mkConst `Absent
  let nonFunction := mkApp zero missing
  report env "function-before-bad-argument" nonFunction "fun" nonFunction

  let badArgument := mkApp (mkConst ``Nat.succ) missing
  report env "argument-after-good-function" badArgument "unknown" missing

  let badPiDomain := mkForall `x .default zero missing
  report env "pi-domain-before-body" badPiDomain "type" zero

  let badLambdaDomain := mkLambda `x .default zero missing
  report env "lambda-domain-before-body" badLambdaDomain "type" zero

  let badProjectionSubject := mkProj `Absent (2^80) missing
  report env "projection-subject-before-index" badProjectionSubject "unknown" missing

  let badProjectionShape := mkProj ``Nat 2 (mkConst ``Nat.zero)
  report env "projection-shape" badProjectionShape "projection" badProjectionShape
