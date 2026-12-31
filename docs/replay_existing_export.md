# 既存 export から選んだ宣言を再検査する

`--from-export` は既にある `modules.jsonl` を `ModuleExport.read` で開き、Lean export を作り直さずに選んだ宣言と依存先を再検査します。読み込み時に header の digest と `EXPORTED` 件数を確認し、指定した `Std` などの module が header に含まれることを確かめます。`ModuleReplay.merge_modules` が export に記録された内部 / 公開 view と同名宣言の競合を解決し、`run` は訪れた宣言の metadata を比較します。

## 大きな replay を root 範囲に分ける

ホスト再起動などで長い処理が中断される場合は、`--root-shard=INDEX/COUNT` を使います。全宣言名を辞書順に並べ、隣接する root をできるだけ同じ件数になるよう分けます。各 shard は自分の root ごとに依存閉包をたどり、依存先も通常どおり検査して metadata を比較します。

```powershell
ruby tools/module_replay.rb --from-export=tmp/Std/modules.jsonl --steps=2000000 --root-shard=1/8 Std
ruby tools/module_replay.rb --from-export=tmp/Std/modules.jsonl --steps=2000000 --root-shard=2/8 Std
```

```mermaid
flowchart TD
  E[既存 export] --> S[宣言名を辞書順に整列]
  S --> P[root 集合を 1/N ... N/N に分割]
  P --> R[この shard の各 root]
  R --> D[依存閉包を再帰的に検査]
  D --> M[metadata と export origin を照合]
  M --> O[結果 JSON と coverage JSON を保存]
```

出力は `tmp/replay-existing/Std/selected-shard-0001-of-0008.json`、同名の `.coverage.json`、progress JSONL です。coverage 記録には `recordVersion`、Lean toolchain、step limit、export の SHA-256、分割規則、root 件数を保存します。失敗や blocked が依存閉包に一つでもある場合、`dependencyClosureChecked` と `partitionComplete` は `false` になり、`checkedRoots` からも除かれます。各 shard の `coverage.complete` は常に `false` です。このリポジトリには shard 群の集約検証器がないため、個別 shard や複数の shard の成功だけで全体 replay 完了とは判断できません。全 root 範囲を実行したかは `partition.index/count` と `checkedRoots` を見て確認してください。同じ export を使っていない shard は `exportSha256` が異なります。

## shard 群の厳密な集約監査

`audit_replay_shards.rb` は shard を再実行せず、coverage と結果 JSON を読み取り専用で監査します。全 shard の coverage path を渡してください。

```powershell
$coverageArgs = 1..8 | ForEach-Object { "--coverage=tmp/replay-existing/Std/selected-shard-{0:D4}-of-0008.coverage.json" -f $_ }
ruby tools/audit_replay_shards.rb --from-export=tmp/Std/modules.jsonl --target=Std @coverageArgs
```

成功するには、記録 version、対象、export digest、Lean toolchain、step limit、checker fingerprint が一致し、全 partition 番号が重複なく一度ずつ揃う必要があります。監査は export から名前順 root ranges を再計算し、各 range、結果ファイルの SHA-256、各 outcome、重複した依存先の outcome 一貫性を検査します。欠落 shard、古い checker、異なる step limit、書き換わった結果 JSON は拒否されます。

```mermaid
flowchart LR
  A[coverage records] --> B[version / export / checker / toolchain / steps]
  B --> C[partition IDs: exactly 1..N]
  C --> D[export から root ranges を再計算]
  D --> E[result digest と accepted outcomes]
  E --> F[重複 dependency outcome の一貫性]
  F --> G[rootCoverageComplete]
  G --> H[monolithic rule / origin / visibility は未実施と明記]
```

監査結果の `rootCoverageComplete: true` は全 root range の結果が揃い、記録上の root と依存閉包の outcome が受理されたことを示します。全宣言を同じカーネル環境で一括検査した意味ではありません。`fullMonolithicChecks` の rule、origin、visibility は `false` のままで、全体 replay の証明として扱わないでください。

`COUNT` は正の整数で、`INDEX` は 1 から `COUNT` までです。root 数より `COUNT` が大きい場合は空の shard が発生するため、その分割数は使わないでください。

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

全体モードは `ModuleReplay.run` を export 内の全宣言から開始し、結果名が統合後の宣言名と一致することを確認します。全体、選択、shard の各経路は同じ kind 別の状態と detail を照合します。例えば inductive は `checked`、constructor / recursor は `generated`、quotient は `primitive`、axiom は `assumed` で、partial definition の `checked` には `partial`、unsafe definition の `checked` には `unsafe` が付きます。名前だけで許可状態の集合に入ることは成功扱いしません。選択再検査は `failed` と `blocked` を正確な detail 形式で保存して診断に使いますが、終了コードは失敗になります。全体モードは失敗結果が一つでもあれば終了コードは成功になりません。同じ名前が複数モジュールから届く場合は通常の競合解決で一つの宣言にまとめるため、全体結果の件数は JSONL の物理行数でなく、統合後の異なる宣言名の数です。結果 JSON は宣言名をキーに、状態と付加情報を配列で保存します。その後、通常の全体再検査と同じ公理名、宣言の出所、補助名、公開 view、recursor 規則数を検証します。全体結果は `replay.json`、進捗は `progress.jsonl` に保存します。大きな Std export での `--all` 実行はこの手順では起動していません。

選ぶ宣言名を複数渡す場合は `--only-file=PATH` を使えます。UTF-8 のテキストで、1行に宣言名を一つだけ書きます。改行は LF / CRLF のどちらも使え、最後の改行は任意です。名前の文字列はそのまま扱うため、アポストロフィや日本語を含む名前もシェルの引数引用なしで渡せます。

```text
O'Brien.theorem
Unicode.雪の補題
```

```powershell
ruby tools/module_replay.rb `
  --from-export="<既存 export のパス>/modules.jsonl" `
  --steps=2000000 `
  --only-file="<宣言名一覧のパス>/roots.txt" `
  Std
```

空ファイル、空行、重複名、BOM 付き UTF-8、不正な UTF-8、存在しないファイルは、export の読み込みや replay を始める前にエラーになります。行の前後に空白を足しても名前の一部として保持するため、宣言が見つからなければ unknown declaration として失敗します。`--only` と `--only-file` は同時に指定できません。`--from-export` と使う場合は `--steps` も明示してください。

入力の確認範囲も区別します。`ModuleExport.read` は `modules.jsonl` の SHA-256 と `.header` に記録された `EXPORTED` 行数を照合します。ヘッダーを残したままファイルを改行位置で切り詰めても、digest または行数が合わず読み込みに失敗します。`--all` の結果名検査は、この読み込み済み artifact に載った宣言をすべて処理したことを確認します。artifact と `.header` の両方を別の短い内容に合わせて作り直した場合に、元の Lean module にあった宣言の欠落まで判定する独立の署名や既知の完全件数はありません。したがって「全体」は入力 artifact に記録された範囲を指し、元の module 全体との独立した完全性証明ではありません。

shard の結果ファイルにも同じ境界があります。coverage record の `resultSha256` は結果ファイルとの食い違いを見つけますが、coverage record 自体に署名はありません。結果と record の両方を書き換えて digest を更新すれば、監査だけでは実際に replay を実行した記録か確かめられません。監査は宣言の種類ごとの status と detail も照合し、例えば inductive の `Nat` が `primitive` と報告されたケースを拒否します。この照合は誤ったラベルを検出しますが、記録の真正性を証明するものではありません。

このモードでは module target、`--only` root、`--steps` を明示します。source export は読み取りだけです。replay の記録は現在の checkout 内 `tmp/replay-existing/Std/` に書き、source export がその出力先に置かれている場合は停止します。選択した root が export にない場合は、宣言を検査する前に報告します。

`selected-progress.jsonl` は訪れた宣言ごとの進捗、`selected.json` は `checked` / `generated` / `primitive` / `assumed` / `failed` / `blocked` の結果を保持します。失敗時は端末にも `failed` と依存による `blocked` の理由を個別に表示します。

`test/module_replay_test.rb` は小さな fixture だけを使います。`test_existing_export_read_is_read_only_and_checks_target_header` は単一 `--only` 引数、`test_only_file_preserves_apostrophes_and_unicode_through_cli` はアポストロフィと日本語を含む一覧ファイルおよび CRLF、`test_only_file_rejects_missing_empty_invalid_and_duplicate_inputs` は不完全な一覧を確認します。`test_from_export_all_replays_every_exported_declaration` は全体結果の形と改行位置で切った prefix の拒否を確認します。いずれも source export を変更せず、Std や Init の大きな export は開きません。

再検査時の式デコードと `TermIndex` のメモリ範囲は[replay のメモリと式の索引](replay_memory.md)に記載しています。
