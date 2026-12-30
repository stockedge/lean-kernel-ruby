module
import all Lean.Shell
import Lean.CoreM
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Bitwise.Basic
public meta import Lean.Elab.Command
open Lean

private meta def fits (env : Environment) (e : Expr) (limit : Nat) : IO Bool := do
  -- 試行ごとに専用スレッドで開始する。上限 0 は無制限なので、
  -- 上限を 1 増やし、λ の照会でその 1 回分を先に消費する。
  let task ← IO.asTask (prio := .dedicated) do
    Lean.Internal.setMaxHeartbeat (limit + 1).toUSize
    let id := mkLambda `x .default (mkSort .zero) (mkBVar 0)
    unless (Kernel.whnf env {} id).isOk do throw (IO.userError "warmup failed")
    match Kernel.whnf env {} e with
    | .ok _ => pure true
    | .error .deterministicTimeout => pure false
    | .error _ => throw (IO.userError "unexpected kernel error")
  IO.ofExcept task.get

private meta def cost (env : Environment) (e : Expr) : IO Nat := do
  if ← fits env e 0 then return 0
  -- 上限を倍にしながら成功する点を探し、最後に二分探索で境界を決める。
  let mut low := 0
  let mut high := 1
  while !(← fits env e high) do
    low := high
    high := 2 * high
    if high > 4096 then throw (IO.userError "limit exceeded")
  while low + 1 < high do
    let mid := (low + high) / 2
    if ← fits env e mid then high := mid else low := mid
  return high

private structure CostPair where
  left : Nat
  right : Nat

private axiom neutral : Nat
private def costId (x : Nat) := x
private def costDouble (x : Nat) := Nat.add (costId x) (costId x)

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let id := mkLambda `x .default n (mkBVar 0)
  let z := mkRawNatLit 0
  let one := mkRawNatLit 1
  let succ := mkApp (mkConst ``Nat.succ)
  let add := mkApp2 (mkConst ``Nat.add)
  let letId := fun e => mkLet `x n e (mkBVar 0)
  let beta := mkApp id
  let pair := mkApp2 (mkConst ``CostPair.mk) (beta one) z
  let first := fun e => mkProj ``CostPair 0 e
  let recN := mkApp3 (mkConst ``Nat.rec [.one]) (mkLambda `_ .default n n) z
    (mkLambda `i .default n (mkLambda `r .default n (succ (mkBVar 0))))
  let twice := mkApp (mkConst ``costDouble)
  let run := mkApp recN
  let readPair := mkApp3 (mkConst ``CostPair.rec [.one])
    (mkLambda `p .default (mkConst ``CostPair) n)
    (mkLambda `x .default n (mkLambda `y .default n (add (mkBVar 1) (mkBVar 0)))) pair
  let renamed := mkApp (mkLambda `y .default n (mkBVar 0)) one
  let implicitId := mkApp (mkLambda `x .implicit n (mkBVar 0)) one
  let renamedLet := mkLet `y n one (mkBVar 0)
  let x := mkConst ``neutral
  -- 同じ定数でも、通常の import では本体が見えない場合がある。
  let imported ← importModules #[{ module := `Init.Data.Nat }] {} (level := .exported)
  let decl := Declaration.axiomDecl ⟨⟨``neutral, [], n⟩, false⟩
  let .ok visible := imported.addDeclCore 0 0 decl none | throwError "neutral declaration failed"
  for op in [``Nat.add, ``Nat.mul, ``Nat.sub, ``Nat.pow, ``Nat.div, ``Nat.mod, ``Nat.beq, ``Nat.ble,
      ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight] do
    for (suffix, a, b) in [("L", x, one), ("R", one, x), ("Z", x, z)] do
      let term := mkApp2 (mkConst op) a b
      IO.println s!"WHNFCOST {op}{suffix} {← cost env term}"
      IO.println s!"IMPORTED {op}{suffix} {← cost visible term}"
  for (label, e) in [("raw", one), ("rename", add (beta one) renamed),
    ("implicit", add (beta one) implicitId), ("letName", add (letId one) renamedLet),
    ("recName", add (run (beta one)) (run renamed)),
    ("delta", twice (beta one)), ("multi", twice (twice one)), ("pair", readPair),
    ("recPair", run readPair), ("recTwice", run (twice one)), ("recRec", run (run (beta one))),
    ("shareRec", add (run (beta one)) (run one)), ("shareDelta", add (twice one) (twice one)),
    ("shareLet", add (letId (beta one)) (beta one)), ("recAdd", run (add (beta one) (beta one))),
    ("id", id), ("beta", beta z), ("nested", beta (letId (beta z))),
    ("shared", add (beta one) (beta one)), ("first", first pair),
    ("both", add (first pair) (first pair)), ("annotation", beta (mkMData {} (beta z))),
    ("rec", mkApp recN (mkRawNatLit 4)), ("recSucc", mkApp recN (succ (beta one))),
    ("recLet", mkApp recN (letId (beta one))), ("recProj", mkApp recN (first pair))] do
    IO.println s!"WHNFCOST {label} {← cost env e}"
