# 明示的 heartbeat 加算

Lean 4.37.1 の `check_heartbeat` はスレッドの累計値を先に 1 増やし、その後で上限を検査します。式の構文比較は別経路で、`expr_eq_fn` と `budgeted_expr_eq_fn` が比較中に仕事量を数え、終了時に `add_heartbeats` で累計へ加えます。budgeted 比較では、結果が不一致または予算切れでも、実際に消費した予算だけが加算されます。予算切れを試みただけで残量を減らさなかった単位は加算されません。

```mermaid
flowchart TD
    A[式のbudgeted比較] --> B[比較単位を消費]
    B --> C{比較終了}
    C --> D[初期予算から残量を引く]
    D --> E[スレッドheartbeatへ加算]
    E --> F{次のcheck_heartbeat}
    F -->|呼び出し| G[heartbeatを1増やす]
    G --> H{累計が上限を超えたか}
    H -->|はい| I[deterministicTimeout]
    H -->|いいえ| J[処理を続ける]
```

Ruby は `Budget.add_heartbeats` でこの遅延加算を表します。加算時点では上限例外を出さず、後続の `Budget#tick` が検査します。budgeted 比較は消費した予算を加算し、通常の `Terms.expr_eqv?` / `Terms.expr_equal?` はハッシュ確認後に実際に訪れる複合ノードの数を反復処理で数えます。比較APIはスレッド単位のカウンターに加算し、テストでは独立した `Counter` を注入できます。

`ruby tools/heartbeat_accounting_probe.rb` は native C++ wrapper を使い、項を構築した後に比較関数の前後だけで `get_num_heartbeats` を読みます。Lean と Ruby の結果と heartbeat 差分を同じラベルで比較し、不一致や行の欠落があれば失敗します。現行の7ケースは binder 不一致、ネストした適用、予算切れ、ハッシュ不一致を含み、結果と差分が一致します。生成物がない場合は Lean 4.37.1 と libc++ headers を指定して `tools/build_heartbeat_accounting_native.ps1` を実行します。Ruby の加算規則は `ruby test/heartbeat_accounting_test.rb` で固定ケースと深い式を確認します。

## 残る差

Lean runtime は mimalloc の割当回数も heartbeat に加えます。Ruby の GC とオブジェクト割当は別実装なので、Ruby 側のプロセス全体で発生する割当由来の単位は再現できません。通常比較の Ruby 計数は式ハッシュと TermIndex と同じ構文走査に基づき、共有ペアの扱いは Ruby 配列のオブジェクト同一性で近似します。native probe は直接呼んだ比較関数内の公式差分を7ケースで照合します。全ての共有 DAG、metadata payload、メタデータ SourceInfo、カーネル検査全体の割当を含む経路の一致は未確認です。宣言検査やカーネル簡約の `Budget#tick` は従来どおり Ruby の処理ステップを数えます。
