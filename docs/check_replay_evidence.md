# 検証済み replay evidence の再確認

`tools/check_replay_evidence.rb` は `tools/verified_replay.rb` が残した manifest と artifact を読み直します。replay は再実行しません。1つの対象を確認するには manifest を指定します。

```powershell
ruby tools/verified_replay.rb `
  --from-export="../upstream/tmp/Init.Prelude/modules.jsonl" `
  --target=Init.Prelude `
  --steps=2000000

ruby tools/check_replay_evidence.rb `
  tmp/verified-replay/Init.Prelude/<run-id>/manifest.json
```

Manifest は `export`, `exportHeader`, `progress`, `result`, `processLog` の相対 path と SHA-256 を記録します。再確認側は重複 JSON key を拒否し、各 artifact の hash を再計算します。export と header の組を `ModuleReplay.read_existing_export` で読み、manifest の target が module list と ROOTS に含まれることを検査します。最終 result は `FullReplayAudit.audit` で全宣言名と kind 別 outcome を検証します。進捗 JSONL は `ReplayProgress::Auditor` で完全な coverage と result との一致を確認します。

```mermaid
flowchart TD
  M["manifest.json"] --> H["5 artifacts の SHA-256 を再計算"]
  H --> X["export + header + target を検証"]
  H --> R["replay.json の全名と outcome を再検証"]
  H --> P["progress.jsonl と result の一致を確認"]
  S["現在の checker / wrapper / toolchain"] --> C["manifest の source fingerprint と照合"]
  X --> G["すべての再計算 gate が通る"]
  R --> G
  P --> G
  C --> G
```

出力の `manifestClaimsMatch` は、manifest に書かれた結果と独立に再計算した結果が一致したことを示します。チェック側は manifest の `audit` booleans を根拠として採用せず、hash、coverage、outcome、progress consistency、current source fingerprint を再確認します。現在の `ModuleReplay.checker_fingerprint`、`tools/verified_replay.rb`、`tools/replay_progress.rb`、`lean-toolchain` を照合します。process record は exit code 0、signal なし、target、`--all`、step limit、export path を含むことを検査します。

## Init / Std / Lean をまとめる

別々に生成した target manifest を1つの aggregate manifest から参照できます。`manifestPath` は aggregate manifest からの相対 path、`sha256` はその child manifest の SHA-256 です。

```json
{
  "manifestVersion": 1,
  "kind": "aggregate",
  "targets": [
    { "manifestPath": "Init/manifest.json", "sha256": "..." },
    { "manifestPath": "Std/manifest.json", "sha256": "..." },
    { "manifestPath": "Lean/manifest.json", "sha256": "..." }
  ]
}
```

Aggregate check は child manifest の hash を確認したあと、各 target を通常どおり個別に検証します。target は重複できず、名前は root の `Init`、`Std`、`Lean` でちょうど1つずつです。`Init.Prelude` のような submodule は aggregate 条件を満たしません。1つの manifest を直接指定すれば、任意の `Init.*`、`Std.*`、`Lean.*` target を単独で確認できます。

## 境界

これは artifact 間の整合性チェックです。manifest と process log は署名されていないため、記録されたプロセスが本当にその command を実行したこと、記録された exit code が真実であることは暗号学的には証明できません。checker は replay を再実行せず、export と結果が現在の validator に合うかを読み取り検査します。`sourceRevision` は manifest の記録で、署名済みの provenance ではありません。

```powershell
ruby -Itest test/check_replay_evidence_test.rb
```
