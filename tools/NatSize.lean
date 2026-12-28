import Lean.CoreM
open Lean

-- 同じ環境を使い、登録の成否と計算時の例外を別々に調べる。
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [0, 1, 2^63, 2^64 - 1, 2^64, 2^128 - 1, 2^128] do
    let decl := Declaration.defnDecl {
      name := `testSize, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n,
      hints := .opaque, safety := .safe }
    IO.println s!"SIZE literal {n} 0 {(env.addDeclCore 0 100000 decl none).isOk}"
  for (op, a, b) in [(``Nat.pow, 2, 1), (``Nat.pow, 2, 2), (``Nat.pow, 2, 3),
      (``Nat.pow, 1, 2^32), (``Nat.shiftLeft, 1, 63), (``Nat.shiftLeft, 1, 64),
      (``Nat.shiftLeft, 0, 2^32), (``Nat.shiftLeft, 1, 2^32),
      (``Nat.add, 2^64 - 1, 1), (``Nat.mul, 2^63, 2)] do
    let e := mkApp2 (mkConst op) (mkRawNatLit a) (mkRawNatLit b)
    -- isOk は等しいかどうかにかかわらず、比較を完了したことを表す。
    IO.println s!"SIZE {op} {a} {b} {(Kernel.isDefEq env {} e (mkRawNatLit 3)).isOk}"
  let n := mkConst ``Nat
  let zero := mkRawNatLit 0
  let prop := mkApp3 (mkConst ``Eq [.one]) n zero zero
  let refl := fun i ↦ mkApp2 (mkConst ``Eq.refl [.one]) n (mkRawNatLit i)
  let motive := mkLambda `i .default n prop
  let step := mkLambda `i .default n (mkLambda `h .default prop (mkBVar 0))
  let big := mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit 3)
  let proof := mkApp4 (mkConst ``Nat.rec [.zero]) motive (refl 0) step big
  let _ ← ofExceptKernelException (Kernel.check env {} proof)
  for i in [0, 1] do
    let same ← ofExceptKernelException (Kernel.isDefEq env {} proof (refl i))
    IO.println s!"PROOF {i} {same}"
