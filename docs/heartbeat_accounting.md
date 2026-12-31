# 明示的 heartbeat 加算

Lean 4.37.1 の runtime には別々の heartbeat カウンタがあります。`interrupt.cpp` の `g_heartbeat` は `reset_heartbeat` で初期化され、`check_heartbeat` がこの値を 1 増やしてから上限を検査します。`alloc.cpp` の `lean_g_tls.heartbeat` は `set_heartbeats` で設定され、式の構文比較などの仕事量計測に使われます。native fixture は両方を個別に初期化しています。Ruby も `kernel_counter` と `explicit_counter` を分け、カーネル検査の tick が式比較の遅延加算を誤って消費しないようにします。

式の構文比較は `lean_g_tls.heartbeat` 側の経路で、`expr_eq_fn` と `budgeted_expr_eq_fn` が比較中に仕事量を数え、終了時に `add_heartbeats` で累計へ加えます。budgeted 比較では、結果が不一致または予算切れでも、実際に消費した予算だけが加算されます。予算切れを試みただけで残量を減らさなかった単位は加算されません。

```mermaid
flowchart TD
    subgraph alloc.cpp の lean_g_tls.heartbeat
      A[式のbudgeted比較] --> B[比較単位を消費]
      B --> C{比較終了}
      C --> D[実際の消費分を加算]
    end
    subgraph interrupt.cpp の g_heartbeat
      E[check_heartbeat 呼び出し] --> F[累計を1増やす]
      F --> G{累計が上限を超えたか}
      G -->|はい| H[deterministicTimeout]
      G -->|いいえ| I[処理を続ける]
    end
```

Ruby は `Budget.add_heartbeats` で alloc.cpp 側の遅延加算を表します。加算時点では上限例外を出さず、カーネル検査の `Budget#tick` は別の `kernel_counter` を進めます。budgeted 比較は消費した予算を `explicit_counter` に加算し、通常の `Terms.expr_eqv?` / `Terms.expr_equal?` はハッシュ確認後に実際に訪れる複合ノードの数を反復処理で数えます。比較APIはスレッド単位のカウンターに加算し、テストでは独立した `Counter` を注入できます。

`ruby tools/heartbeat_accounting_probe.rb` は native C++ wrapper を使い、項を構築した後に比較関数の前後だけで alloc.cpp 側の `get_num_heartbeats` を読みます。Lean と Ruby の結果と heartbeat 差分を同じラベルで比較し、不一致や行の欠落があれば失敗します。現行の7ケースは binder 不一致、ネストした適用、予算切れ、ハッシュ不一致を含み、結果と差分が一致します。

`ruby tools/check_system_placement_probe.rb` は native `check_system` 経路を loose variable、キャンセル、sort、累積2回目の timeout、上限到達後のキャンセルに加え、定義的等価性、弱頭簡約、Nat.rec で照合します。定義的等価性の閾値fixtureは alpha 同値、連続 binder、binder domain、mixed lam/pi、metadata、beta 簡約後に等しい別の body を含みます。alpha / nested-alpha と alpha-equivalent domain は max heartbeat 1 で成功し、beta-equivalent bodies は 9 で timeout、10 で成功します。metadata 比較は 1 で timeout、2 で成功し、mixed lam/pi は 14 で timeout、15 で不一致を返します。

`Syntax.missing` を含む `DataValue.ofSyntax` の比較では、DataValue の構成子フィールドを数え落とさないようにします。詳細と小さな native 閾値probeは [Syntax.missing を含む metadata 比較の予算](heartbeat_metadata_budget.md) を参照してください。

追加の閾値行列は metadata を含む式、`Subtype` の値投影と依存する証明投影、それらを包む metadata を使い、`infer_type`、完全検査の `type_checker.check`、定義的等価性を別々に測ります。Ruby は `kernel_infer_type` を `infer_type` に、`Checker#infer` を完全検査に対応させ、全て同じ上限で native と照合します。metadata application は infer で3、完全検査で5が最小成功上限です。依存 projection は infer で7、完全検査で44、proof projection を含む defeq は47、metadata 付き defeq は48が最小成功上限でした。各行の直前の上限では timeout し、Lean と Ruby が全て一致します。

```mermaid
flowchart LR
    A[Expr] --> B{実行経路}
    B -->|infer_only| C[infer_type_core と metadata / projection]
    B -->|full check| D[引数・依存 projection の検証]
    B -->|defeq| E[quick compare と再帰比較]
    C --> F[check_system ごとに heartbeat]
    D --> F
    E --> F
    F --> G{上限超過}
    G -->|はい| H[timeout]
    G -->|いいえ| I[続行]
```

whnf fixture は sort と raw Nat literal の fast path が cancel token を観測せず、定数は check_system に入ることを確認します。Nat.rec fixture は同一の motive / zero / succ 分岐を使い、raw Nat literal と `Nat.zero` constructor の両方を major premise にして、recursor reducer の infer / whnf callback に入る heartbeat 上限を比較します。raw literal は上限6で timeout、7で成功し、constructor は7で timeout、8で成功します。既存の `SYS_NATIVE` 行では status が check の順序と例外を検証し、`official_alloc_delta` は `get_num_heartbeats` による割当側の計測値です。Ruby の `ruby_check_delta` は `g_heartbeat` 相当の検査回数なので、両者の数値一致は判定しません。生成物がない場合は Lean 4.37.1 と libc++ headers を指定して `tools/build_heartbeat_accounting_native.ps1` を実行します。Ruby の加算規則は `ruby test/heartbeat_accounting_test.rb` で固定ケースと深い式を確認します。

## 残る差

Lean runtime は mimalloc の割当回数も heartbeat に加えます。Ruby の GC とオブジェクト割当は別実装なので、Ruby 側のプロセス全体で発生する割当由来の単位は再現できません。通常比較の Ruby 計数は式ハッシュと TermIndex と同じ構文走査に基づき、共有ペアの扱いは Ruby 配列のオブジェクト同一性で近似します。native probe は直接呼んだ比較関数内の公式差分を7ケースで照合します。全ての共有 DAG、metadata payload、メタデータ SourceInfo、カーネル検査全体の割当を含む経路の一致は未確認です。宣言検査やカーネル簡約の `Budget#tick` は従来どおり Ruby の処理ステップを数えます。
