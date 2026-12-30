import Lean.CoreM
open Lean

structure MatrixParam (A : Type) where
  value : A

structure MatrixPair (A : Type) where
  hidden : Nat
  value : A

structure MatrixDep (A : Type) where
  value : A
  proof : value = value

inductive MatrixExists : Prop where
  | intro (n : Nat) : MatrixExists

inductive MatrixProof : Prop where
  | intro (p : Nat.zero = Nat.zero) : MatrixProof

inductive MatrixDepProp : Prop where
  | intro (n : Nat) (p : n = n) : MatrixDepProp

inductive MatrixListTree : Type 1 where
  | node : List MatrixListTree → MatrixListTree

mutual
  inductive MatrixA : Type where
    | base : MatrixA
    | fromB : MatrixB → MatrixA

  inductive MatrixB : Type where
    | base : MatrixB
    | fromA : MatrixA → MatrixB
end

private def projVerdict (env : Environment) (label : String) (term expected : Expr) : CoreM Unit := do
  match Kernel.check env {} term with
  | .ok actual =>
    let equal ← ofExceptKernelException (Kernel.isDefEq env {} actual expected)
    IO.println s!"PMAT {label} {actual == expected} {equal}"
    if !equal then
      IO.println s!"PMAT-ACTUAL {label} {actual}"
      IO.println s!"PMAT-EXPECTED {label} {expected}"
  | .error _ => IO.println s!"PMAT {label} rejected"

private def rejectVerdict (env : Environment) (label : String) (subject term : Expr) : CoreM Unit := do
  match Kernel.check env {} subject with
  | .error _ => throwError s!"invalid subject in negative projection case {label}"
  | .ok _ => pure ()
  match Kernel.check env {} term with
  | .ok actual => IO.println s!"PMAT {label} accepted {repr actual}"
  | .error _ => IO.println s!"PMAT {label} rejected"

private def whnfVerdict (env : Environment) (label : String) (term expected : Expr) : CoreM Unit := do
  match Kernel.check env {} term with
  | .error _ => throwError s!"ill-typed recursor case {label}"
  | .ok _ => pure ()
  let actual ← ofExceptKernelException (Kernel.whnf env {} term)
  IO.println s!"PMAT {label} {actual == expected}"

#eval show CoreM Unit from do
  let env ← getEnv
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let t := mkRawNatLit 7

  let pair := mkApp3 (mkConst ``MatrixPair.mk) nat zero t
  let pairTerm := mkLambda `A .default (mkSort .one)
    (mkLambda `x .default (mkApp (mkConst ``MatrixPair) (mkBVar 0))
      (mkProj ``MatrixPair 1 (mkBVar 0)))
  let pairExpected := mkForall `A .default (mkSort .one)
    (mkForall `x .default (mkApp (mkConst ``MatrixPair) (mkBVar 0)) (mkBVar 1))
  projVerdict env "pair_outer_substitution" pairTerm pairExpected
  projVerdict env "pair_value" (mkProj ``MatrixPair 1 pair) nat
  rejectVerdict env "pair_out_of_bounds" pair (mkProj ``MatrixPair 2 pair)
  rejectVerdict env "wrong_subject_type" zero (mkProj ``MatrixPair 0 zero)
  rejectVerdict env "wrong_structure_name" pair (mkProj ``MatrixParam 0 pair)
  rejectVerdict env "oversized_index" pair (mkProj ``MatrixPair (2 ^ 63) pair)

  let depTerm := mkLambda `A .default (mkSort .one)
    (mkLambda `x .default (mkApp (mkConst ``MatrixDep) (mkBVar 0))
      (mkProj ``MatrixDep 1 (mkBVar 0)))
  let depField := mkProj ``MatrixDep 0 (mkBVar 0)
  let depEq := mkApp3 (mkConst ``Eq [.one]) (mkBVar 1) depField depField
  let depExpected := mkForall `A .default (mkSort .one)
    (mkForall `x .default (mkApp (mkConst ``MatrixDep) (mkBVar 0)) depEq)
  projVerdict env "dependent_field_substitution" depTerm depExpected

  let existsValue := mkApp (mkConst ``MatrixExists.intro) t
  rejectVerdict env "prop_data_field" existsValue (mkProj ``MatrixExists 0 existsValue)
  let proofField := mkApp3 (mkConst ``Eq [.one]) nat zero zero
  let proofValue := mkApp (mkConst ``MatrixProof.intro) (mkApp2 (mkConst ``Eq.refl [.one]) nat zero)
  projVerdict env "prop_proof_field" (mkProj ``MatrixProof 0 proofValue) proofField
  let depProof := mkApp2 (mkConst ``MatrixDepProp.intro) t (mkApp2 (mkConst ``Eq.refl [.one]) nat t)
  rejectVerdict env "prop_dependent_hidden_data" depProof (mkProj ``MatrixDepProp 1 depProof)

  let listTree := mkApp (mkConst ``List [.one]) (mkConst ``MatrixListTree)
  let listMotive := mkLambda `xs .default listTree nat
  let treeMotive := mkLambda `x .default (mkConst ``MatrixListTree) nat
  let nodeMinor := mkLambda `xs .default listTree (mkLambda `ih .default nat (mkRawNatLit 42))
  let nilMinor := zero
  let consMinor := mkLambda `a .default (mkConst ``MatrixListTree)
    (mkLambda `xs .default listTree
      (mkLambda `ih .default nat (mkLambda `ihs .default nat zero)))
  let treeMajor := mkApp (mkConst ``MatrixListTree.node)
    (mkApp (mkConst ``List.nil [.one]) (mkConst ``MatrixListTree))
  let treeRec := mkAppN (mkConst ``MatrixListTree.rec [.one])
    #[treeMotive, listMotive, nodeMinor, nilMinor, consMinor, treeMajor]
  whnfVerdict env "nested_recursor" treeRec (mkRawNatLit 42)

  let motiveA := mkLambda `x .default (mkConst ``MatrixA) nat
  let motiveB := mkLambda `x .default (mkConst ``MatrixB) nat
  let aFromB := mkLambda `b .default (mkConst ``MatrixB) (mkLambda `ih .default nat t)
  let bFromA := mkLambda `a .default (mkConst ``MatrixA) (mkLambda `ih .default nat zero)
  let mutualRec := mkAppN (mkConst ``MatrixA.rec [.one])
    #[motiveA, motiveB, zero, aFromB, zero, bFromA, mkConst ``MatrixA.base]
  whnfVerdict env "mutual_recursor" mutualRec zero
