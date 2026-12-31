# Expr のハッシュと等値比較

このページでは、Lean 4.37.1 の式ハッシュと等値比較を Ruby 実装と照合した範囲を説明します。

```mermaid
flowchart LR
  E[Expr] --> H[32 bit hash]
  H --> P[候補の絞り込み]
  E --> Q[式の種類ごとの比較]
  Q --> M[metadata は payload も比較]
  Q --> N[Name は文字列・数値の成分を区別]
  P --> Q
```

ハッシュ値の一致は式の等値を意味しません。等値判定では式の種類に応じて子式、Name、universe level、binder 情報などを比較します。metadata を持つ式では、metadata の payload も比較対象です。ハッシュ計算自体は metadata payload を含めず、metadata 本体の式を使います。

## 確認した内容

`ruby tools/expr_hash_native_probe.rb` は、Lean 4.37.1 の C++ `lean::hash` / `lean::is_equal` / `lean_expr_equal` と Ruby 実装を直接比較します。現行プローブでは次を含む 27 行を照合し、すべて一致しました。

- Name の引用成分、階層成分、数値成分、文字列の数字成分、大きな数値成分、特殊文字
- 64 bit 境界と複数語にまたがる Nat、Unicode 文字列、projection
- 空・文字列・Nat の metadata と、payload の異なる metadata
- Syntax metadata の SourceInfo 差、binder 名と binder 情報、let の nondep フラグ
- quoted/hierarchical Name、数値/文字列 Name 成分、巨大 Nat と Unicode 文字列の一致・不一致

ネイティブ版を作るには、Lean 4.37.1 のソースと libc++ headers が必要です。ビルド後にプローブを実行します。

```powershell
powershell -ExecutionPolicy Bypass -File tools/build_expr_hash_native.ps1 `
  -LeanSourceRoot "$env:TEMP/lean4-v4.37.1-typechecker-src" `
  -LibcxxInclude "$env:TEMP/llvm-23.1.3-libcxx-headers/libcxx/include"
ruby tools/expr_hash_native_probe.rb
```

Ruby 側の単体テストは `ruby -Itest test/expr_hash_test.rb` で実行します。これらの比較は列挙した入力に対する確認であり、すべての Expr 形状や metadata payload の網羅を主張するものではありません。
