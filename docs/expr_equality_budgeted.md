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

## metadata の値と Syntax

エクスポートされた metadata は `DataValue` のタグ付き JSON です。`ofString` は文字列の UTF-8 バイト数を数え、
`ofBool`、`ofName`、`ofNat`、`ofInt` は通常の値比較をします。`ofSyntax` は DataValue のフィールド数、
Syntax のコンストラクターにあるオブジェクト参照数、配列の要素数、文字列の終端 NUL バイト、巨大整数の limb bytes を
両方の展開形について数えます。JSON のプロパティ数そのものを予算にはしません。
この Ruby 版では、エクスポーターが使うタグ付き形式の `Syntax.missing`、`atom`、`node`、`ident` と
`SourceInfo.none`、`synthetic`、`original` を読み取ります。`Substring.Raw`、名前、preresolved リストの
コンストラクターとフィールドも Lean の実行時オブジェクト数に換算します。

`Syntax.structEq` は `SourceInfo` を結果比較から除きます。位置、元の文字列、SourceInfo の配列や文字列は
payload の予算には入りますが、SourceInfo だけが違う二つの Syntax は一致できます。たとえば Syntax.atom の
`none` と `synthetic` を比べた公式境界では、予算 15 は未確定、16 は一致でした。
区別が必要な値を独自の JSON 形で直接渡した場合、Ruby 側は実行時に再現できない型タグを推測しません。

実行可能な Ruby/Lean 照合 probe は [expr_equality_budgeted_probe.rb](../tools/expr_equality_budgeted_probe.rb) です。
`ruby tools/expr_equality_budgeted_probe.rb` を実行すると、Ruby runner が Lean probe に同じ `é` を二度 stdin で渡します。
Lean は別々に読み込んだ文字列で string literal、ofString、Syntax payload の just-below / first-true 境界を比較し、
Ruby runner がすべての公式出力行と照合します。

```ruby
MiniLean::Terms.expr_equal_budgeted(left, right, 100)
# => :true, :false, または :exhausted
```

共有部分式の有無とハッシュ不一致の早期判定も、同じ照合 probe の行で確認できます。

## 深い式と共有 DAG

比較処理と Syntax の検査は明示的なスタックで進むため、Ruby の呼び出しスタックの深さに依存しません。
下図の `app` の関数側をたどる処理はスパインを一段ずつ検査し、同じ式ペアを再訪した場合は同一性キャッシュを使います。
ただし Lean と同じ予算規則なので、共有 DAG でも各比較で訪れるスパイン分の予算は必要です。

```mermaid
flowchart LR
  A[比較ペアをスタックへ] --> B[ハッシュを照合]
  B -->|不一致| F[false]
  B -->|一致| C[ノード分の予算を消費]
  C --> D[子ペアを順番に積む]
  D --> E{ペアを既に訪問?}
  E -->|yes| G[保存済み結果を使う]
  E -->|no| A
  G --> H[残りの子を調べる]
```

照合 probe は 512 段の `app` と 12 段の共有 DAG を Lean 4.37.1 に直接渡し、予算が足りない境界と
最初に成功する予算を Ruby と照合します。Ruby の unit test はさらに 6,000 段の式、4,000 段の lambda と
Syntax tree を使い、深い右側の子や metadata でも `SystemStackError` が起きないことを確認します。

`expr_equal_budgeted` は binder 名と implicit 指定を含め、`expr_eqv_budgeted` はそれらを無視します。
どちらも通常の構文比較と同様に metadata を比較します。実装根拠は Lean 4.37.1 の
`src/kernel/expr_eq_fn.cpp` にある `budgeted_expr_eq_fn` です。
