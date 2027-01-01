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

### `nearest_local` の走査を減らす

`ComparisonCache#term_key` は、式が参照する一番近い局所変数を使って、キャッシュ key を親の局所文脈へ戻します。従来は key を作るたびに `map_vars` で式全体を再走査していました。同じ大きな部分式を何度も比べると、索引に形が登録済みでも走査時間が繰り返し発生します。

`TermIndex` は各構造 id に、根から見た自由 de Bruijn index の要約を追加します。0〜55 は Ruby の小さな Integer bitset に保持します。`app` などは子の要約を合成し、`lam` / `pi` / `let` の本体では束縛ぶん index を右へずらします。metadata は本体の要約を引き継ぎ、射影や let の型・値など、束縛を導入しない子はそのまま合成します。束縛名と binder info は alpha 索引の既存規則に従うため、ここでの要約も alpha 同値を保ちます。

index が56以上の自由変数を含むときは overflow 印を残して要約だけで答えません。後続の束縛で大きな index が小さい範囲まで下がる可能性があるためです。その場合は従来の反復 `map_vars` で正確に計算します。overflow が無い項は bitset の最下位 bit が最近接 index です。この制限により、メモリ量は変数番号の大きさに比例しません。キャッシュ key と文脈移動の規則は変えていません。

日本語図で表すと、子の index を束縛の数だけずらしてから bitset を合わせます。範囲外の枝があれば exact fallback に渡します。

```mermaid
flowchart TD
  A[各子の構造 id] --> B[自由 index bitset]
  B --> C{lam / pi / let 本体?}
  C -->|はい| D[束縛数だけ index を下げる]
  C -->|いいえ| E[そのまま合成]
  D --> F{範囲外 index あり?}
  E --> F
  F -->|なし| G[最下位 bit が最近接 index]
  F -->|あり| H[従来の map_vars で正確に求める]
```

旧走査との differential test は、全てのテスト項について旧式の `map_vars` 結果と比較します。共有 DAG、全 binder 種別、metadata、射影、負の index、極端に大きい index、overflow が binder を通って小さい範囲へ入るケースを含みます。summary を無効にした比較を旧アルゴリズムの対照にして、501 node まで伸ばす項の `term_key` を250回呼ぶと、summary なしは1.686秒 / 540,186 allocated objects、summary ありは1.258秒 / 381,768 allocated objectsでした。どちらも502個の構造 id を索引化しました。summary は alpha 索引だけにあり、各 id に Ruby の immediate Integer を一つ保存します。単発の初回呼び出しでは要約構築のコストが加わるため、この測定は共有部分式を順に含む連続した比較列での結果です。合成式の小さな測定であり、Std replay 全体の速度や完了を予測する値ではありません。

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

Std の重い宣言を診断する場合は `--max-rss-mib=N` を指定できます。`ProcessMemory.sample` を宣言処理の前後と `--profile-memory-interval` ごとに読み、現在 RSS が閾値以上になったらこの診断 replay のメインスレッドだけに専用例外を送り、watcher を `ensure` で停止します。標準出力には `status: incomplete`, `reason: max-rss-exceeded` と観測値を出し、終了コード75を返します。これは成功 replay や証拠記録ではありません。RSS が取得できない環境でも制限を黙って無視せず、`reason: rss-unavailable` で incomplete 終了します。既存の checker / OS 制限や別プロセスには変更を加えません。

`--slow-only=SECONDS` は指定時間以上の scope だけを stderr に残します。scope が閾値を超えてから start を遅れて記録し、必要な場合だけ bounded main-thread stack を間隔ごとに出します。stack event はその時の current / peak RSS を含みます。`--max-rss-mib` を同時に使うと、RSS watcher は `--profile-memory-interval`（既定1秒）で診断プロセスだけを監視します。RSS の poll 間隔を短くしても stack の出力頻度は増えず、`--profile-stack-interval` の指定間隔を守ります。

```powershell
ruby tools/profile_replay.rb `
  --from-export="../fulllean-611ffcd/tmp/Lean/modules.jsonl" `
  --steps=150000 `
  --all `
  --max-rss-mib=4096 `
  --profile-memory-interval=2 `
  --slow-only=60 `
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

`declaration` scope は依存先の再帰検査も含みます。`check` scope は `install_value`, restricted declaration, または inductive family のその宣言の処理を計測します。入れ子イベントで依存先の時間と親の時間を分けて読んでください。RSS ceiling による中断や `rss-unavailable` は stdout の incomplete JSON で確認し、診断ファイルの末尾だけを見て全体完了と判定しないでください。

```powershell
ruby -Itest test/profile_replay_test.rb
```
