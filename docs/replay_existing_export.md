# 既存 export から選んだ宣言を再検査する

`--from-export` は既にある `modules.jsonl` を `ModuleExport.read` で開き、Lean export を作り直さずに選んだ宣言と依存先を再検査します。読み込み時に header の digest と `EXPORTED` 件数を確認し、指定した `Std` などの module が header に含まれることを確かめます。`ModuleReplay.merge_modules` が export に記録された内部 / 公開 view と同名宣言の競合を解決し、`run` は訪れた宣言の metadata を比較します。

```mermaid
flowchart LR
  A[既存 modules.jsonl と header] -->|read only| B[ModuleExport.read]
  B --> C[digest / 件数 / target を検証]
  C --> D[同名宣言と公開範囲を統合]
  D --> E{実行範囲}
  E -->|--only=NAME| F[選んだ root と依存先を再検査]
  E -->|--all| G[export 内の全宣言を再検査]
  F --> H[宣言 metadata を照合]
  G --> H
  H --> I[完了 / failed / blocked を記録]
  I --> J[この checkout の tmp/replay-existing]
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

同じ既存 export の全宣言を再検査する場合は `--all` を明示します。これは `--only` と同時に使えず、`--from-export` と明示的な `--steps` が必要です。選択モードの `--only` には `--only=名前` 形式を使います。PowerShell からも引数一つとして渡せる形です。

```powershell
ruby tools/module_replay.rb `
  --from-export="<既存 Std export のパス>/modules.jsonl" `
  --steps=2000000 `
  --all `
  Std
```

全体モードは `ModuleReplay.run` を export 内の全宣言から開始し、結果名が統合後の宣言名と一致すること、各結果が `checked` / `generated` / `primitive` / `assumed` のいずれかであることを確認します。同じ名前が複数モジュールから届く場合は通常の競合解決で一つの宣言にまとめるため、全体結果の件数は JSONL の物理行数でなく、統合後の異なる宣言名の数です。結果 JSON は宣言名をキーに、状態と付加情報を配列で保存します。その後、通常の全体再検査と同じ公理名、宣言の出所、補助名、公開 view、recursor 規則数を検証します。1件でも宣言名が欠けるか、`failed` / `blocked` / `missing` / `cycle` など許可外の結果になれば終了コードは成功になりません。全体結果は `replay.json`、進捗は `progress.jsonl` に保存します。大きな Std export での `--all` 実行はこの手順では起動していません。

入力の確認範囲も区別します。`ModuleExport.read` は `modules.jsonl` の SHA-256 と `.header` に記録された `EXPORTED` 行数を照合します。ヘッダーを残したままファイルを改行位置で切り詰めても、digest または行数が合わず読み込みに失敗します。`--all` の結果名検査は、この読み込み済み artifact に載った宣言をすべて処理したことを確認します。artifact と `.header` の両方を別の短い内容に合わせて作り直した場合に、元の Lean module にあった宣言の欠落まで判定する独立の署名や既知の完全件数はありません。したがって「全体」は入力 artifact に記録された範囲を指し、元の module 全体との独立した完全性証明ではありません。

このモードでは module target、`--only` root、`--steps` を明示します。source export は読み取りだけです。replay の記録は現在の checkout 内 `tmp/replay-existing/Std/` に書き、source export がその出力先に置かれている場合は停止します。選択した root が export にない場合は、宣言を検査する前に報告します。

`selected-progress.jsonl` は訪れた宣言ごとの進捗、`selected.json` は `checked` / `generated` / `primitive` / `assumed` / `failed` / `blocked` の結果を保持します。失敗時は端末にも `failed` と依存による `blocked` の理由を個別に表示します。

`test/module_replay_test.rb` の `test_existing_export_read_is_read_only_and_checks_target_header` は一件の小さな fixture を一時ディレクトリに作り、`ModuleExport.read`、metadata 比較、target 検証、単一の `--only` CLI 引数、source と header の不変を確認します。`test_from_export_all_replays_every_exported_declaration` は小さな fixture 全体を `--all` で再検査し、宣言名、結果の形、改行位置で切った prefix の拒否、source の不変を確認します。Std や Init の大きな export はこれらのテストでは開きません。
