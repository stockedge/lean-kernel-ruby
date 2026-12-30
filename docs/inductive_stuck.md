# 帰納型の stuck 判定と再帰子の簡約

`MiniLean::Inductive#inductive_is_stuck` は Lean 4.37.1 の公開ヘルパーと同じ順序で再帰子を調べます。
再帰子でない式やmajor premiseがまだない式では `nil` を返します。通常の再帰子ではmajor premiseをWHNFにしてからstuck callbackへ渡し、callbackが返した式または `nil` をそのまま返します。K再帰子はmajor premiseをWHNFにしますが、stuck callbackを呼ばず `nil` を返します。

```ruby
checker.inductive_is_stuck(recursor_application, context,
                           whnf: ->(major) { checker.whnf(major, context) },
                           is_stuck: ->(major) { stuck_expression_or_nil })

# block形式も使えます。whnf: は省略するとchecker.whnfを使います。
checker.inductive_is_stuck(recursor_application) do |whnf_major|
  expected_major == whnf_major ? sentinel_expression : nil
end
```

callbackはWHNF後のmajor premiseだけを受け取ります。再帰子呼び出しのmajor premiseより後ろにある余剰引数は、このcallbackには渡しません。通常の計算規則が適用されたときは、再構成した規則の右辺に余剰引数を戻して適用します。

```mermaid
flowchart TD
  A[再帰子の適用式] --> B{再帰子として登録済みか}
  B -->|いいえ| N[nil]
  B -->|はい| C{major premiseがあるか}
  C -->|いいえ| N
  C -->|はい| D[major premiseをWHNF]
  D --> E{K再帰子か}
  E -->|はい| N
  E -->|いいえ| F[stuck callbackにWHNF値を渡す]
  F --> G[callbackの式またはnilを返す]
```

```mermaid
flowchart TD
  A[再帰子の計算規則] --> B[major indexから主引数を選ぶ]
  B --> C{K規則か}
  C -->|はい| D[型と構成子を照合]
  C -->|いいえ| E[主引数をWHNF]
  D --> F{構成子規則があるか}
  E --> F
  F -->|いいえ| G{大きい除去が許される構造体か}
  G -->|はい| H[構造体のη展開を調べる]
  G -->|いいえ| I[stuckのまま返す]
  H --> J[計算規則の右辺を作る]
  F -->|はい| J
  J --> K[フィールドと余剰引数を適用]
```

`tools/inductive_stuck_probe.rb` は `STUCK I <case> <code>` 行をRuby側で出します。codeはcallback呼出し数を100倍、WHNF呼出し数を10倍し、戻り値がsentinelなら2、別の式なら3を加えた値です。これによりK再帰子の `10` は、WHNFが一回行われcallbackは抑止されたことを表します。

| 入力 | 期待code | 確認点 |
|---|---:|---|
| `Nat.zero` をmajorにする | 112 | WHNF後にcallbackがsentinelを返す |
| 局所変数をmajorにする | 112 | stuck項をcallbackに渡す |
| `majorAlias` をmajorにする | 112 | 定義をWHNFして `1` を渡す |
| major後に余剰引数を置く | 112 | major位置を保つ |
| majorを省略する | 0 | WHNFもcallbackも呼ばない |
| 再帰子以外 | 0 | callbackを呼ばない |
| K再帰子 | 10 | majorをWHNFしてcallbackを抑止 |

`tools/InductiveWhnf.lean` はLean 4.37.1の `Kernel.whnf` を直接呼び、`Expr` の等価比較で次の6件を検証します。Ruby側の同じ入力は `tools/inductive_stuck_probe.rb` にあります。`tools/inductive_whnf_parity_probe.rb` は両出力のラベルを照合し、Lean・Rubyの各期待結果がすべて `true` であることを検査します。

| ケース | 公式Kernel.whnfの期待形 | 確認点 |
|---|---|---|
| ctor | `Nat.zero` | Natの構成子規則 |
| alias | `Nat.zero` | aliasを展開したmajorの規則適用 |
| extra | `Nat.zero Nat.zero` | 規則適用後も余剰引数を保つ |
| k | `Nat.zero` | `True.rec` のK規則 |
| eta | `probeStruct.1` | 構造体ηから第0フィールドを得る |
| stuck | `Nat.rec … stuckNat` | opaque majorを簡約しない |

同じLean probeで `majorAlias` 単体のWHNFも調べます。結果は `mkRawNatLit 1` で、コンストラクタ式や `Nat.zero` ではありません。Leanの `mkNatLit` はこの比較で使う生リテラルと同じExprを作らないため、probeでは `mkRawNatLit` を使っています。

```mermaid
flowchart LR
  A[Lean.Kernel.whnfで6式を評価] --> B[Expr等価比較で期待形を確認]
  C[Ruby kernel_whnfで同等の6式を評価] --> D[Ruby側の期待形を確認]
  B --> E[parity probeがラベルとtrue結果を照合]
  D --> E
  F[majorAlias] --> G[LeanとRubyでWHNF]
  G --> H[生Natリテラル1を確認]
```

```sh
ruby tools/inductive_whnf_parity_probe.rb
ruby tools/inductive_stuck_probe.rb
ruby -Itest test/inductive_stuck_test.rb
```
