# heartbeat 消費量の照合

Lean 4.37.1 の kernel は `type_checker::infer_type_core`、`whnf_core`、`is_def_eq_core` の入口で
`check_system` を呼び、各呼出しで heartbeat を一つ進めます。Ruby は `Budget` を共有し、同じ役割の推論・簡約・比較入口で数えます。推論キャッシュは lookup の前に公式の検査点を通るため、hit でも一回分を数えます。

```mermaid
flowchart TD
  A[宣言の式を検査] --> B{式の処理}
  B --> C[infer_type_core相当]
  B --> D[whnf_core相当]
  B --> E[is_def_eq_core相当]
  C --> F[check_systemでheartbeat加算]
  D --> F
  E --> F
  F --> G{型推論または簡約キャッシュ}
  G -->|hit| H[型または弱頭形を返す]
  G -->|miss| I[子式を検査して結果を保存]
  I --> H
```

`Nat.add` の公式型には引数の `borrowed` 注釈があります。Ruby の標準 `Prelude` も型にこの注釈を保持し、教育用の再帰的な加算本体は引き続き使います。注釈は型の比較とキャッシュキーに残り、表示や定義的等価性では本体の型として扱います。

`tools/Limits.lean` と `tools/limit_probe.rb` は、入れ子let、定数展開、構造体射影を組み合わせた式を両側で検査します。各値は宣言が通る最小heartbeatで、Ruby単独の固定値は `test/heartbeat_cache_test.rb` にあります。

| 式 | 最小heartbeat |
|---|---:|
| 入れ子letと同じ式の再利用 | 33 |
| let内の構造体射影 | 38 |
| 定数と射影の組合せ | 32 |
| 単独の射影 | 19 |
| 同じ射影を二回使う | 30 |
| 二つの射影を二組使う | 38 |
| β簡約後の射影 | 36 |
| 射影値を複数回再利用 | 41 |

公式比較probeは、Lean 4.37.1ソースディレクトリを引数に受け取り、既存の深さ・heartbeat比較を実行します。

```powershell
ruby tools/heartbeat_cache_probe.rb C:\\path\\to\\lean4-v4.37.1
ruby -Itest test/heartbeat_cache_test.rb
```
