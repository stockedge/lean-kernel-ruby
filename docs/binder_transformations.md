# 束縛変換で保つ名前と属性

Lean の式では binder の名前と `BinderInfo` が式の一部です。名前が省略された匿名名 `Name.anonymous` と、文字列 `_` から作った名前は別の値です。`nondep` let のフラグも名前と別に保持します。

```mermaid
flowchart LR
    A[lam / forallE / letE] --> B[名前]
    A --> C[BinderInfo または nondep]
    A --> D[型・値・本体]
    D --> E[shift / instantiate / abstract / beta / level substitution]
    E --> F[変換後の式]
    B --> F
    C --> F
```

`terms.rb` の変換は、BVar や level を置き換えるときも binder の名前と属性を引き継ぎます。局所文脈から式を組み立てる経路では、名前が `nil` のとき匿名名を使います。文字 `_` は明示された名前としてそのまま残します。これにより匿名の implicit binder / nondependent let と、文字 `_` の binder が `Expr.equal?` では異なる式として保たれます。`Expr.eqv?` は従来どおり binder 名を同一視します。

検証は [Lean 4.37.1 の変換比較](../tools/BinderTransformations.lean) と [Ruby 側の比較器](../tools/binder_transformations_probe.rb) の7行で行います。対象は `liftLooseBVars`, `instantiate`, `instantiateRev`, `abstract`, `beta`, let を含む shift、`instantiateLevelParams` です。局所文脈の Lean 比較は [LocalContext のガイド](local_ctx_binding.md) にあります。

`BinderInfo.rec` は Lean の公開 Lean 式 API にはありません。C++ kernel が使う内部 binder 属性に対応する Ruby 内部経路は、[Ruby の回帰テスト](../test/binder_metadata_test.rb) で匿名名が保たれることを確認します。この内部ケースを Lean の公開 API と直接比較したとは扱いません。

```powershell
ruby -Ilib tools/binder_transformations_probe.rb
ruby -Itest test/binder_metadata_test.rb
ruby -Itest test/local_context_binding_test.rb
```
