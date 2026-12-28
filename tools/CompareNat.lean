-- 両側の式と判定結果を同時に出力する。
private def compareNat (label : String) (a b : Expr) : CoreM Unit := do
  let close := fun body ↦ mkLambda `n .default (mkConst ``Nat) body
  let left := close a
  let right := close b
  let result ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} left right)
  let row := Json.arr #[toJson label, encodeTerm left, encodeTerm right, toJson result]
  IO.println ("COMPARE " ++ row.compress)

#eval show CoreM Unit from do
  let n := mkBVar 0
  let add := mkApp2 (mkConst ``Nat.add)
  let succ := mkApp (mkConst ``Nat.succ)
  compareNat "right-zero" (add n (mkRawNatLit 0)) n
  compareNat "left-zero" (add (mkRawNatLit 0) n) n
  compareNat "open-succ" (add n (succ n)) (succ (add n n))
  compareNat "large" (add n (mkRawNatLit 100000)) (succ (add n (mkRawNatLit 99999)))
  compareNat "distinct" (add n (mkRawNatLit 101)) (add n (mkRawNatLit 102))
  compareNat "neutral" (add n (mkRawNatLit 1)) (add (mkRawNatLit 1) n)
