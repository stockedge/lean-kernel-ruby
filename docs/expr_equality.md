# Exprの構文比較と索引

Lean 4.37.1 には二つの構文比較があります。`Expr.eqv` はλとΠのbinder名・binder info、およびlet名を無視します。`Expr.equal` はこれらを比較します。両方ともletのnondep flag、metadata、射影名と番号、式本体、宇宙levelを比較します。

Rubyの `MiniLean::Terms.expr_eqv?` と `expr_equal?` がそれぞれ対応します。`ComparisonCache#expr_eqv?` と `expr_equal?` も、キャッシュが既に持つ索引を使って同じ判定を返します。通常のterm cache共有はeqv相当、厳密なsyntax keyはequal相当です。

```mermaid
flowchart TD
  E[Expr pair] --> Q{比較API}
  Q -->|expr_eqv?| A[名前とbinder infoを無視]
  Q -->|expr_equal?| S[名前とbinder infoを比較]
  A --> C[let nondep・metadata・projection・levelを比較]
  S --> C
  C --> K[対応するTermIndex IDだけを共有]
```

metadataの最上位KVMapはentry順が構文に含まれます。Rubyではordered pair配列とHash略記を受け付け、どちらもentry順を保って索引化します。entry値のJSON object内でのフィールド順は、通常のデータ値として比較します。

束縛形の alpha key と adaptive packing は[let alpha key の解説](term_index_let_alpha.md)、省略値を含む厳密比較・budgeted 比較の規則は[束縛名と既定値の解説](binder_equality_canonicalization.md)を参照してください。

```powershell
ruby tools/expr_equality_probe.rb
ruby -Itest test/expr_equality_test.rb
```

probeは同じ構文ペアをLeanの `Expr.eqv` / `Expr.equal` とRubyの公開APIへ渡します。binder名とinfo、let name/nondep、metadataの値と順序、projection、宇宙levelを含みます。
