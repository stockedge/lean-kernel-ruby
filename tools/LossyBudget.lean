import Lean.CoreM
import Init.Data.String.Lemmas.Lossy

open Lean

-- 公式の補助定理を別名で再登録する。依存宣言のインポートは計測に含めない。
#eval show CoreM Unit from do
  let env ← getEnv
  let name := Name.num `_private.Init.Data.String.Lemmas.Lossy 0 ++
    `String.fromUTF8Lossy_surrogate_append._proof_1_10
  let some (.thmInfo info) := env.find? name | throwError "missing {name}"
  let decl := Declaration.thmDecl { info with name := `lossProbe, all := [`lossProbe] }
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
