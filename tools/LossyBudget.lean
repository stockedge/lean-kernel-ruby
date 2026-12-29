import Lean.CoreM
import Init.Data.String.Lemmas.Lossy

open Lean

-- 公式の補助定理を別名で再登録する。依存宣言のインポートは計測に含めない。
#eval show CoreM Unit from do
  let env ← getEnv
  let name := Name.num `_private.Init.Data.String.Lemmas.Lossy 0 ++
    `String.fromUTF8Lossy_surrogate_append._proof_1_10
  let some (.thmInfo info) := env.find? name | throwError "missing {name}"
  -- 小さい反例を探すときだけ、型と証明に現れる二つの探索上限を同時に置換する。
  let x := (← IO.getEnv "LOSSY_X").bind String.toNat?
  let y := (← IO.getEnv "LOSSY_Y").bind String.toNat?
  let resize := fun (e : Expr) => e.replace fun
    | .lit (.natVal 32) => x.map mkRawNatLit
    | .lit (.natVal 64) => y.map mkRawNatLit
    | _ => none
  let decl := Declaration.thmDecl { info with
    name := `lossProbe, all := [`lossProbe],
    type := resize info.type, value := resize info.value }
  -- 各試行を専用スレッドで開始し、前の試行の消費量を引き継がない。
  let accepts := fun (budget : Nat) => (Task.spawn (prio := .dedicated) fun _ =>
    match env.addDeclCore budget.toUSize 100000 decl none with
    | .ok _ => some true
    | .error .deterministicTimeout => some false
    | .error _ => none).get
  let mut low := 1
  let mut high := 2000000
  while low < high do
    let mid := (low + high) / 2
    match accepts mid with
    | some true => high := mid
    | some false => low := mid + 1
    | none => throwError "unexpected kernel error at {mid}"
  unless accepts high == some true && accepts (high - 1) == some false do
    throwError "threshold outside search range"
  IO.println s!"COST {name} {high} ok"
  -- 計測用の環境だけ診断を有効にし、二分探索の試行は集計に含めない。
  let base := (env.toKernelEnv.enableDiag true).resetDiag
  let .ok checked := base.addDeclCore 0 100000 decl none | throwError "diagnostic replay failed"
  for (key, count) in checked.getDiagnostics.unfoldCounter do
    IO.println s!"UNFOLD {key} {count}"
