# 組み込み宣言の型メタデータ

Prelude が組み立てる組み込み宣言について、公式 Lean 4.37.1 の環境に登録された型を Ruby と直接比較する。比較対象は 19 個の宣言の universe parameter 名と順序、および型式全体である。型式の比較には binder 名、binder info、定数の universe 引数、`Nat.add` 型に含まれる metadata も含める。自然数の universe shorthand は Lean の `succ` level 構造として符号化する。universe parameter 名や内部 hygiene 名を置き換えずに比較する。

```text
Lean 4.37.1 getConstInfo ──┐
                          ├─ JSON 形式の型 / level params を照合
Ruby Prelude constant_info┘
```

この照合で見つかった差は、`Eq` の universe parameter 名、Eq/List/Subtype の binder 名と implicitness、`String.ofList` と `Char.ofNat` の binder 名でした。Ruby の該当する宣言を公式型に揃え、`Nat.succ` の binder 名も `n` に合わせています。`Nat.add` の borrowed metadata は公式型に残るため、比較器はこれを落とさず照合します。

Lean が不要な Ruby 回帰テストは `ruby -Itest test/builtin_type_test.rb` です。公式環境との完全な型比較は `ruby tools/builtin_type_probe.rb` で実行します。比較範囲は宣言の型メタデータであり、値、本体、reducibility hint、安全性など declaration info 全体を検証するものではありません。
