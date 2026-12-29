import Lean.CoreM
open Lean

-- 環境拡張は初期化時に登録する。読み込み側で環境を作る前に三つとも用意する。
initialize firstCounter : EnvExtension Nat ← registerEnvExtension (pure 0) (trackGen := true)
initialize secondCounter : EnvExtension Nat ←
  registerEnvExtension (pure 10) (asyncMode := .local) (trackGen := true)
initialize scratchCounter : EnvExtension Nat ← registerEnvExtension (pure 0)
initialize sharedCounter : EnvExtension Nat ← registerEnvExtension (pure 5) (asyncMode := .sync)
initialize mainView : EnvExtension Nat ← registerEnvExtension (pure 0) (asyncMode := .async .mainEnv)
initialize workerView : EnvExtension Nat ← registerEnvExtension (pure 0) (asyncMode := .async .asyncEnv)
