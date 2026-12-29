import Lean.CoreM
open Lean

axiom UnknownNat : Nat
def ignoreBoth (_ _ : Nat) : Nat := 0

structure DelayBox where
  val : Nat

def delayedBox (i : Nat) : DelayBox :=
  Nat.rec (motive := fun _ => DelayBox) ⟨i⟩ (fun _ prev => prev) (Nat.pow 2 3)

private def outcome {α : Type} : Except Kernel.Exception α → String
  | .ok _ => "ok"
  | .error (.other msg) => s!"other {msg}"
  | .error _ => "unexpected"

-- 同じ環境を使い、登録の成否と計算時の例外を別々に調べる。
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [0, 1, 2^63, 2^64 - 1, 2^64, 2^128 - 1, 2^128] do
    let decl := Declaration.defnDecl {
      name := `testSize, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n,
      hints := .opaque, safety := .safe }
    IO.println s!"SIZE literal {n} 0 {outcome (env.addDeclCore 0 100000 decl none)}"
  for (op, a, b) in [(``Nat.pow, 2, 1), (``Nat.pow, 2, 2), (``Nat.pow, 2, 3),
      (``Nat.pow, 1, 2^32), (``Nat.shiftLeft, 1, 63), (``Nat.shiftLeft, 1, 64),
      (``Nat.shiftLeft, 0, 2^32), (``Nat.shiftLeft, 1, 2^32),
      (``Nat.add, 2^64 - 1, 1), (``Nat.mul, 2^63, 2)] do
    let e := mkApp2 (mkConst op) (mkRawNatLit a) (mkRawNatLit b)
    -- 比較を完了できた場合は等しいかどうかにかかわらず ok とする。
    IO.println s!"SIZE {op} {a} {b} {outcome (Kernel.isDefEq env {} e (mkRawNatLit 3))}"
  let n := mkConst ``Nat
  let zero := mkRawNatLit 0
  let prop := mkApp3 (mkConst ``Eq [.one]) n zero zero
  let refl := fun i ↦ mkApp2 (mkConst ``Eq.refl [.one]) n (mkRawNatLit i)
  let motive := mkLambda `i .default n prop
  let step := mkLambda `i .default n (mkLambda `h .default prop (mkBVar 0))
  let big := mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit 3)
  let ignore := mkApp2 (mkConst ``ignoreBoth)
  let same ← ofExceptKernelException
    (Kernel.isDefEq env {} (ignore big zero) (ignore zero (mkRawNatLit 1)))
  let forced := Kernel.isDefEq env {} (ignore zero big) (ignore (mkRawNatLit 1) zero)
  IO.println s!"ORDER {same} {forced.isOk}"
  let partialCall := mkApp (mkConst ``ignoreBoth) big
  for (a, b) in [(partialCall, ignore zero zero), (ignore zero zero, partialCall)] do
    IO.println s!"ARITY {outcome (Kernel.isDefEq env {} a b)}"
  let major := mkApp (mkLambda `x .default n (mkBVar 0)) (mkConst ``UnknownNat)
  let next := mkLambda `i .default n (mkLambda `acc .default n (mkBVar 0))
  let stuck := mkApp4 (mkConst ``Nat.rec [.one]) (mkLambda `i .default n n) zero next major
  let result ← ofExceptKernelException (Kernel.whnf env {} stuck)
  IO.println s!"STUCK {result == stuck}"
  for op in [``Nat.add, ``Nat.mul, ``Nat.beq, ``Nat.ble, ``Nat.sub, ``Nat.mod, ``Nat.div, ``Nat.pow] do
    let e := mkApp2 (mkConst op) (mkConst ``UnknownNat) big
    IO.println s!"SHORT {op} {(Kernel.whnf env {} e).isOk}"
  let succ := mkConst ``Nat.succ
  let wrapped := mkApp (mkLambda `x .default n (mkBVar 0)) big
  let same ← ofExceptKernelException (Kernel.isDefEq env {} (mkApp succ big) (mkApp succ wrapped))
  IO.println s!"PRED {same}"
  let wrappedZero := mkApp (mkLambda `x .default n (mkBVar 0)) zero
  let field := fun a => mkProj ``DelayBox 0 (mkApp (mkConst ``delayedBox) a)
  let sameField ← ofExceptKernelException (Kernel.isDefEq env {} (field zero) (field wrappedZero))
  IO.println s!"PROJ {sameField} {(Kernel.whnf env {} (field zero)).isOk}"
  let proof := mkApp4 (mkConst ``Nat.rec [.zero]) motive (refl 0) step big
  let _ ← ofExceptKernelException (Kernel.check env {} proof)
  for i in [0, 1] do
    let same ← ofExceptKernelException (Kernel.isDefEq env {} proof (refl i))
    IO.println s!"PROOF {i} {same}"
