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
  let mul := mkApp2 (mkConst ``Nat.mul)
  let pow := mkApp2 (mkConst ``Nat.pow)
  let sub := mkApp2 (mkConst ``Nat.sub)
  let z := mkRawNatLit 0
  compareNat "mul-zero" (mul n z) z
  compareNat "zero-mul" (mul z n) z
  compareNat "mul-succ" (mul n (succ n)) (add (mul n n) n)
  compareNat "pow-zero" (pow n z) (mkRawNatLit 1)
  compareNat "pow-succ" (pow n (succ n)) (mul (pow n n) n)
  compareNat "sub-zero" (sub n z) n
  compareNat "sub-succ" (sub n (succ n)) (mkApp (mkConst ``Nat.pred) (sub n n))
  compareNat "pred-succ" (mkApp (mkConst ``Nat.pred) (succ n)) n
  compareNat "sub-self" (sub n n) z
  let beq := mkApp2 (mkConst ``Nat.beq)
  let ble := mkApp2 (mkConst ``Nat.ble)
  compareNat "beq-succ" (beq (succ n) (succ n)) (beq n n)
  compareNat "beq-self" (beq n n) (mkConst ``Bool.true)
  compareNat "beq-zero-succ" (beq z (succ n)) (mkConst ``Bool.false)
  compareNat "beq-succ-zero" (beq (succ n) z) (mkConst ``Bool.false)
  compareNat "ble-zero" (ble z n) (mkConst ``Bool.true)
  compareNat "ble-succ-zero" (ble (succ n) z) (mkConst ``Bool.false)
  compareNat "ble-succ" (ble (succ n) (succ n)) (ble n n)
  compareNat "ble-self" (ble n n) (mkConst ``Bool.true)

-- 同じ変数番号でも、証明の文脈と自然数の文脈で結論が変わる。
#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let z := mkRawNatLit 0
  let p := mkApp3 (mkConst ``Eq [Level.one]) n z z
  let selector := fun t i ↦
    mkLambda `x .default t (mkLambda `y .default t (mkBVar i))
  let pFn ← mkArrow p (← mkArrow p p)
  let nFn ← mkArrow n (← mkArrow n n)
  let combine ← mkArrow pFn (← mkArrow nFn n)
  let pair := fun i j ↦ mkLambda `f .default combine
    (mkApp2 (mkBVar 0) (selector p i) (selector n j))
  compareNat "proof-selectors" (pair 0 0) (pair 1 0)
  compareNat "distinct-contexts" (pair 0 0) (pair 1 1)
