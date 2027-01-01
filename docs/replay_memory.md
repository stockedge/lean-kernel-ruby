# モジュール再検査のメモリと式の索引

## ログから分かる範囲

`std-23105a0` の `std.log` は、Ruby 4.0.10 が `lib/term_index.rb` の形索引登録中に `rb_darray_realloc_mul_add_without_gc` で停止した記録です。進捗表示は `Std 86400/117262` で、stack は `ModuleReplay#install_value`、`Checker#polymorphic`、`Checker#check`、定義等しさ・WHNF を通って `ComparisonCache#term_key` と `TermIndex#id` に到達しています。したがって、式の形索引が失敗時の割り当て地点だったことは確かです。このログだけでは、それがプロセス内の全メモリ消費の唯一の原因だとは言えません。

再検査中の保持範囲は次の通りです。

```mermaid
flowchart LR
  A[JSONL export] --> B[ModuleNodes: path と byte offset]
  B --> C[訪問した宣言だけ Signature が式を復元]
  C --> D[Checker に検査済み宣言を登録]
  C --> E[宣言の検査中だけ ComparisonCache]
  E --> F[TermIndex の shape cache]
  F --> G[外側の比較が終わると cache を破棄]
  D --> H[後続の依存検査に保持]
```

`ModuleNodes.read_rows` は export の各 `nodes` を即座に式へ展開せず、ファイル、行位置、行サイズ、digest を持つ参照を保存します。`Signature` は宣言を訪れた時に必要な node 表を復元します。`with_comparisons` は外側の比較の開始時に `ComparisonCache` を作り、終了時に `@comparisons` を `nil` に戻します。検査済み宣言を `Checker` に保持するのは、後続の宣言が依存先の型や値を参照するためです。

ログが示した `TermIndex` の形表は一つの大きな宣言の検査中に膨らみます。1,024個までは従来の Array key を使い、それを超えた時だけ、既存 id を保ったまま packed String key に一度変換します。class / leaf / child-node は tag を分け、leaf は同一性のある整数 token に置き換えます。近似 hash で式をまとめる処理ではないため、異なる式を同じ形として扱うことはありません。小さな比較では従来の経路を使い、大きな比較で保持する key 領域を減らします。

## 小さな測定と回帰

[`term_index_memory_probe.rb`](../tools/term_index_memory_probe.rb) は、共有する λ、複数の関数適用、let、束縛変数、2,400個の異なる定数名を含む2,401項の小さな列を3回ずつ索引化し、中央値を出します。4,890個の形が得られました。`ObjectSpace.memsize_of` で index の table / key object graph を数えた結果は、Array key が1,407,808 bytes、packed key が960,448 bytes（31.8%減）でした。時間は0.169秒から0.192秒で、13.8%増、約23 ms の差でした。測定は元の式 graph と WeakMap の内部表、Ruby process RSS を含みません。大きな Std replay のメモリ量や完了を示す数字ではありません。

```powershell
ruby -Itest test/sharing_test.rb
ruby -Itest test/comparison_cache_test.rb
ruby -Itest test/module_replay_test.rb
ruby -Ilib tools/term_index_memory_probe.rb
```

これらはそれぞれ式共有と形索引、比較 cache、fixture を使うモジュール再検査、保持領域と所要時間を確認します。Std 全体の再検査は実行していません。

## 既存 replay の診断

`tools/profile_replay.rb` は既存 export を読み、`module_replay.rb` と同じ選択指定で再検査しながら、宣言へ入る前と checker に渡す前に stderr へ JSON Lines の診断を出します。`finish` には経過時間、GC 回数、割り当て object 数、live slot の差分を含めます。通常の `progress.jsonl` / `replay.json` は作成・更新しません。成功結果は stdout に `profileOnly: true` として出し、失敗宣言は通常の replay と同じく非ゼロで終了します。

```powershell
ruby tools/profile_replay.rb `
  --from-export="../fulllean-611ffcd/tmp/Lean/modules.jsonl" `
  --steps=150000 `
  --all `
  --profile-stack-interval=30 `
  Lean 2> tmp/lean-profile.jsonl
```

`--profile-stack-interval` は省略時に thread backtrace を出しません。指定すると、間隔ごとに稼働中の declaration stack と main thread の最大24 frameを stderr に出します。interval は0.1秒から3600秒までです。プロファイルは診断用で、replay result や checker の公式な証拠記録ではありません。

```mermaid
sequenceDiagram
  participant P as Profiled ModuleReplay
  participant D as Declaration check
  participant C as Checker
  participant W as Optional watcher
  P->>D: start name (before dependencies)
  D->>C: check start name (before kernel call)
  W-->>P: active name + bounded main-thread stack
  C-->>D: result or error
  D-->>P: elapsed, GC delta, status
```

`declaration` scope は依存先の再帰検査も含みます。`check` scope は `install_value`, restricted declaration, または inductive family のその宣言の処理を計測します。入れ子イベントで依存先の時間と親の時間を分けて読んでください。

```powershell
ruby -Itest test/profile_replay_test.rb
```
