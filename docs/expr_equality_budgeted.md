# 予算付き Expr 比較

Lean 4.37.1 の `lean_expr_equal_budgeted` / `lean_expr_eqv_budgeted` は、比較結果を
`false`・`true`・`exhausted` の三値で返します。予算切れは不一致ではなく、判断できなかった状態です。
Ruby 版は `MiniLean::Terms.expr_equal_budgeted(left, right, budget)` と
`expr_eqv_budgeted` で同じ三値を `:false`、`:true`、`:exhausted` として返します。

```mermaid
flowchart TD
  A[式の組を比較] --> B{同じオブジェクト?}
  B -->|yes| T[:true]
  B -->|no| H{式ハッシュが一致?}
  H -->|no| F[:false]
  H -->|yes| C{予算の残り}
  C -->|構造とpayloadを確認できる| D{一致する?}
  C -->|不足| X[:exhausted]
  D -->|yes| T
  D -->|no| F
```

式のキャッシュ済みハッシュが違えば、予算を使う前に `false` を返します。
同じハッシュなら構造比較へ進みます。予算は複合式の比較、アプリケーションのスパイン、metadata の値に使います。
同じ共有ノードの組は一度調べた後キャッシュするため、同じ形を別々に複製した式より
少ない予算で完了する場合があります。つまり予算付き比較では、共有の有無が完了可否に影響します。

```ruby
MiniLean::Terms.expr_equal_budgeted(left, right, 100)
# => :true, :false, または :exhausted
```

Lean 側の実測例は [予算付き比較 probe](../tools/expr_equality_budgeted_probe.lean) にあります。
`lean --run tools/expr_equality_budgeted_probe.lean` で共有部分式の有無とハッシュ不一致の早期判定を確認できます。

`expr_equal_budgeted` は binder 名と implicit 指定を含め、`expr_eqv_budgeted` はそれらを無視します。
どちらも通常の構文比較と同様に metadata を比較します。実装根拠は Lean 4.37.1 の
`src/kernel/expr_eq_fn.cpp` にある `budgeted_expr_eq_fn` です。
