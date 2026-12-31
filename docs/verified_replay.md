# 検証済み replay の証拠 bundle

`tools/verified_replay.rb` は、一つの immutable export target を明示した step limit で新しい Ruby process に replay します。出力は checkout 内の `tmp/verified-replay/` に作る一意な evidence directory に保存します。target lock、stale output、symlink、checkout 外や `tmp` 外の output root がある場合は実行を拒否します。

```powershell
ruby tools/verified_replay.rb `
  --from-export=../upstream-611ffcd/tmp/Init.Prelude/modules.jsonl `
  --target=Init.Prelude `
  --steps=2000000
```

wrapper は child process として `module_replay.rb --all --from-export=... --steps=... --output-root=... TARGET` を実行し、stdout/stderr を `process.log` に stream します。child 完了後に export を再読込して progress と result を照合します。export/header が前後で同じこと、全 declaration name の coverage、kind/safety ごとの status/detail、terminal progress の完全性、progress と `replay.json` の一致、child exit code 0 をすべて確認した場合だけ manifest の `audit.passed` は true です。親 process は child の完了前に export の監査用データを保持しません。

```mermaid
flowchart TD
  A["export / target / steps"] --> B["fresh evidence directory + target lock"]
  B --> C["別 Ruby process: module_replay --all"]
  C --> D["progress.jsonl + replay.json + process.log"]
  D --> E["exact coverage / kind-status checks"]
  D --> F["ReplayProgress terminal consistency"]
  E --> G{"exit 0 and all audits pass?"}
  F --> G
  G -->|yes| H["manifest.json: passed"]
  G -->|no| I["manifest.json: failed evidence"]
```

各 run は `tmp/verified-replay/<target-hash>/<UTC>-<run-id>/` に保存されます。manifest の `artifacts` map は `export`、`exportHeader`、`progress`、`result`、`processLog` ごとに relative path と SHA-256 を記録します。manifest には target、step limit、checker fingerprint、Lean toolchain、Git revision と dirty 状態、wrapper と progress auditor の source hash、child argv/status/timestamps もあります。`audit` の boolean は producer の記録であり、再検査時には hash と validator を再計算します。

プロセス失敗や audit 不合格でも、利用可能な log と replay files は一意な evidence directory に残り、`passed` は false になります。既存 output を上書きしたり、running child を終了したりしません。既存 lock は重複起動として扱い、内容を変更しません。

証拠を再検査するには次を使います。

```powershell
ruby tools/check_replay_evidence.rb PATH\TO\manifest.json
ruby test/verified_replay_test.rb
```
