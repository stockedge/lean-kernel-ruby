# 旧 `--all` replay report のオフライン監査

`tools/audit_full_replay.rb` は、既にある `replay.json` を書き換えずに読み、渡された immutable export と照合します。新しい replay は起動しません。

```powershell
ruby tools/audit_full_replay.rb `
  --report=tmp/Init.Prelude/replay.json `
  --from-export=../upstream-611ffcd/tmp/Init.Prelude/modules.jsonl `
  --target=Init.Prelude
```

監査は export の digest/header と ROOTS を `ModuleReplay.read_existing_export` で検証し、merge 後の全 declaration name と report の key が一致することを確認します。重複 JSON key、欠落・余分な名前は拒否します。最後に現行 `ModuleReplay.validate_replay_results!` を呼び、宣言 kind と safety に対応する status/detail の組を一件ずつ照合します。tuple は kind に対応した正確な長さである必要があり、status の後ろに余分な field があっても拒否します。たとえば axiom の `checked`、partial definition の safety detail 欠落、theorem の `assumed` は通りません。失敗や blocked の outcome も complete `--all` report としては受け付けません。

```mermaid
flowchart LR
  A["immutable modules.jsonl + .header"] --> B["digest と target ROOTS を確認"]
  C["歴史的 replay.json"] --> D["name coverage を全件比較"]
  B --> D
  D --> E["現行 kind/status/detail validator"]
  E --> F["整合した historical evidence"]
  E --> G["audit failure"]
```

`611ffcd` の `--all` 実行も全 declaration name の coverage と成功 status の集合は確認していましたが、現行 validator のような kind ごとの status/detail 検証はありませんでした。この監査はその不足を補い、旧 report の各 tuple を現在の宣言 metadata に照らします。

出力に `resultArtifactOnly: true`、`replayedByAudit: false`、`reportProvenanceVerified: false` が含まれます。report と export の SHA-256、対象 module、宣言数、status 集計も返します。ツールは generic な JSON report に `611ffcd` などの source revision を付けません。JSON report 自体には source revision や元の process exit code が署名付きで記録されないため、このツールはどちらも証明しません。元の stdout/stderr や実行環境も検証しません。結果は export coverage と現行 outcome format の一貫性を示す記録で、当時の process が終了コード 0 で終わった証明ではありません。

実ファイル `../negative-ab9fa60/tmp/Init.Data.List.Basic/modules.jsonl` と同じ directory の `replay.json` を監査した場合、両者の 6,199 declaration names が一致し、現行 validator でも `checked` 5,706、`generated` 477、`assumed` 12、`primitive` 4 を確認できます。この result-only 監査の成功は `progress.jsonl` に全結果が記録されたことを示しません。その directory の progress には 6,197 行だけあり、result report にある `_unsafe_rec` の二つの outcome は含まれていません。進捗記録と最終 report の一致は [`replay_progress.rb`](../tools/replay_progress.rb) で別に調べます。

```powershell
ruby test/audit_full_replay_test.rb
```
