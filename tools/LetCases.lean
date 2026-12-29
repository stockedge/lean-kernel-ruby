private def letCase (label : String) (term : Expr) : CoreM Unit := do
  let result := Lean.Kernel.check (← getEnv) {} term
  let expected := match result with
    | .ok type => encodeTerm type
    | .error _ => Json.null
  IO.println ("LET " ++ (Json.arr #[toJson label, encodeTerm term, expected]).compress)

#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let u := mkSort .one
  let z := mkRawNatLit 0
  let x := mkBVar 0
  let ident := mkLambda `y .default x x
  letCase "simple" (mkLet `x n z x)
  let tagged := Expr.mdata ⟨[(`borrowed, .ofBool true)]⟩ n
  let other := Expr.mdata ⟨[(`borrowed, .ofBool false)]⟩ n
  let .ok same := Kernel.isDefEq (← getEnv) {} tagged other
    | throwError "metadata comparison failed"
  IO.println s!"METAEQ {tagged == other} {same}"
  letCase "metadata" (mkLet `x tagged z (mkLambda `y .default tagged x))
  letCase "dependent" (mkLet `A u n ident)
  letCase "unused" (mkLet `x n z n)
  letCase "unused-bad" (mkLet `x n n z)
  letCase "loose" (mkLet `x n z (mkBVar 1))
  letCase "loose-value" (mkLet `x n x z)
  letCase "alias" (mkLet `A u n (mkLet `B u x ident))
  letCase "gap" (mkLet `A u n (mkLet `unused n z (mkLet `B u (mkBVar 1) ident)))
  letCase "dead-chain" (mkLet `A u n (mkLet `B u x (mkLet `C u x z)))
  letCase "local" (mkLambda `T .default u (mkLet `A u x ident))
  letCase "apply" (mkLet `A u n (mkApp ident z))
  letCase "type-error" (mkLet `x z z z)
  let constant := mkLambda `_ .default n n
  letCase "erase-beta" (mkLet `x n z (mkLet `y (mkApp constant x) z x))
  let typeId := mkLambda `A .default u x
  letCase "keep-beta" (mkLet `A u n (mkLet `y (mkApp typeId x) z x))
  letCase "outer-index" (mkLambda `A .default u (mkLet `x n z (mkLambda `y .default (mkBVar 1) x)))
