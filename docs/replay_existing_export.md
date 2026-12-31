# 既存 export から選んだ宣言を再検査する

`--from-export` は既にある `modules.jsonl` を `ModuleExport.read` で開き、Lean export を作り直さずに選んだ宣言と依存先を再検査します。読み込み時に header の digest と `EXPORTED` 件数を確認し、指定した `Std` などの module が header に含まれることを確かめます。`ModuleReplay.merge_modules` が export に記録された内部 / 公開 view と同名宣言の競合を解決し、`run` は訪れた宣言の metadata を比較します。

```mermaid
flowchart LR
  A[既存 modules.jsonl と header] -->|read only| B[ModuleExport.read]
  B --> C[digest / 件数 / target を検証]
  C --> D[同名宣言と公開範囲を統合]
  D --> E[--only root と依存先を再検査]
  E --> F[宣言 metadata を照合]
  E --> G[成功 / failed / blocked を記録]
  G --> H[この worktree の tmp/replay-existing]
```

PredTrans の focused replay は、既存 Std export の実際のパスを指定して実行します。

```powershell
ruby tools/module_replay.rb `
  --from-export="<既存 Std export のパス>/modules.jsonl" `
  --steps=2000000 `
  --only=Lean.Order.PredTrans.instLawfulMonad `
  Std
```

既存 Std export を使った `Lean.Order.PredTrans.instLawfulMonad` の選択再検査は終了コード 0 で完了しました。選択した宣言と依存先の結果は `checked` 74件、`generated` 19件、`primitive` 3件、`assumed` 2件です。この結果はこの root と到達した依存先だけの記録で、Std 全体の再検査ではありません。

このモードでは module target、`--only` root、`--steps` を明示します。source export は読み取りだけです。replay の記録は現在の checkout 内 `tmp/replay-existing/Std/` に書き、source export がその出力先に置かれている場合は停止します。選択した root が export にない場合は、宣言を検査する前に報告します。

`selected-progress.jsonl` は訪れた宣言ごとの進捗、`selected.json` は `checked` / `generated` / `primitive` / `assumed` / `failed` / `blocked` の結果を保持します。失敗時は端末にも `failed` と依存による `blocked` の理由を個別に表示します。

`test/module_replay_test.rb` の `test_existing_export_read_is_read_only_and_checks_target_header` は一件の小さな fixture を一時ディレクトリに作り、`ModuleExport.read`、metadata 比較、target 検証、source と header の不変を確認します。Std や Init の大きな export はこのテストでは開きません。
