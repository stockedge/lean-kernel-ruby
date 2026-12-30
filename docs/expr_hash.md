# Lean式ハッシュ

`MiniLean::ExprHash.compute(term)` は Lean 4.37.1 の `Expr.Data.hash` と同じ32bit値を返します。名前、宇宙レベル、数値・文字列リテラルを先にハッシュし、ノードごとのタグと子のハッシュを Lean の `mixHash` / `mixHash32` で混ぜます。Ruby側で同じ部分木を何度も調べる処理では、2つ目の引数に `{}.compare_by_identity` を渡して計算済み値を共有できます。

```mermaid
flowchart TD
    A[式ノード] --> B{ノード種別}
    B -->|定数・sort| C[Name / Level のハッシュ]
    B -->|app・binder・let| D[子式ハッシュを順に混合]
    B -->|literal| E[Nat または UTF-8 文字列をハッシュ]
    B -->|metadata| F[metadata payloadを無視して子式を混合]
    B -->|projection| G[型名・index・対象式を混合]
    C --> H[32bit Expr.Data.hash]
    D --> H
    E --> H
    F --> H
    G --> H
```

Leanと同じく、lambda / forall の binder name と binder info、metadata payload は式ハッシュに含みません。`let` の nondep flag は含みます。ハッシュが異なれば構文は異なりますが、同じハッシュだけでは構文一致を証明できないため、比較の早期除外にだけ使います。

## 公式との比較

`ruby tools/expr_hash_probe.rb` は `tools/ExprHash.lean` を Lean 4.37.1 で実行し、Expr、Name、Level、variable ID の結果をRuby実装と照合します。公式fixtureには大きなNat、Unicode、引用されたName成分、mdata、let nondep、projectionを含めています。Ruby単独の回帰試験は `ruby test/expr_hash_test.rb` です。
