# let の alpha key と adaptive packing

Lean の `Expr.eqv` は let の型・値・本体・`nondep` を比べ、let binder 名は無視します。厳密な `Expr.equal` は binder 名も比べます。公式実装は [`expr_eq_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp#L90-L101) で `let_nondep` を常に比較し、名前だけを `CompareBinderInfo` に応じて比較します。

Ruby の式には従来の5要素 let 形 `["let", type, value, body, name]` があり、これは `nondep == false` の省略形です。6要素形では最後に Bool を持ちます。有効な binder name は String または `Names::StructuredName` です。alpha key は有効な Bool を持つ6要素形でも名前だけ除き、false の場合は5要素形と同じ key にします。true は key に残すため、false と true は一致しません。不正な nondep 値や binder name は元の形を保ち、入力検査を飛ばしません。Checker と LocalContext は同じ name / flag の形だけを受理します。

```mermaid
flowchart TD
  A[5要素 let name=x] --> B[既定 nondep=false]
  C[6要素 let name=y nondep=false] --> D[有効な alpha 形へ正規化]
  B --> E[let type value body]
  D --> E
  F[6要素 let name=z nondep=true] --> G[名前を除き true を保持]
  H[不正な name または nondep] --> I[元の形を保持]
  E --> J[threshold 前後で同じ key]
  G --> J
  I --> J
```

同じ alpha normalization を `PACKED_SHAPE_THRESHOLD` の前後で確認します。テストは5要素の既定形、6要素 false/true、structured name、不正な name / flag、strict key を比較し、threshold を越えた後も同じ区別が残ることを検証します。checker の cold / warm 回帰では、valid な let を cache に入れてから不正形を拒否できることも確認します。

```powershell
ruby -Itest test/expr_equality_test.rb --name '/alpha_let_keys|public_expr_equality|checker_accepts_valid_let|checker_rejects_malformed_binders/'
ruby tools/expr_equality_probe.rb
```
