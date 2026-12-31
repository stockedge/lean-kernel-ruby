# Universe level の補助 API

正規化、等価性、大小関係の大きな行列とは別に、Lean 4.37.1 の `level.h` / `level.cpp` が公開する補助関数を直接照合する。`get_undef_param` は raw tree の preorder で最初に見つかった未許可 parameter を返す。`is_explicit` は zero と successor の列だけを explicit とする。`normalizes_to_zero` は max の両枝、imax の右枝だけを調べる。

```mermaid
flowchart TD
  A[raw Level tree] --> B[get_undef_param]
  B --> C[左から preorder]
  C --> D{parameter が許可済み?}
  D -->|no| E[最初の未許可名を返す]
  D -->|yes / 非 parameter| C
  A --> F[is_explicit]
  F --> G{zero または successor chain?}
  G --> H[true / false]
  A --> I[normalizes_to_zero]
  I --> J[max は両枝 / imax は右枝]
  A --> K[to_offset]
  K --> L[先頭の succ 数と残りの base]
  A --> M[is_lt]
  M --> N[depth → kind → optional hash → 子 / Name]
```

`is_lt` の順序は `compare_levels` が normalizer 用に使う順序と別である。C++ は depth と constructor kind を比較し、`use_hash` が true のとき hash を tie-break に使う。その後は parameter / mvar 名、または左右の子を再帰的に比べる。Ruby の `is_lt?` はこの二つの hash モードを受け取る。

`get_undef_param` は `imax u 0` のように正規化すると parameter が消える式でも、raw tree を調べて `u` を返す。parameter の重複は許可リストとの照合で扱い、最初に現れた未許可名だけを返す。

## 直接照合

`tools/LevelHelpers.lean` が同じ Level 値を作り、C++ wrapper が公式 helper を直接呼ぶ。Ruby probe は `is_explicit`、`normalizes_to_zero`、offset の base hash / 加算数、未宣言名、両 `is_lt` モードを行ごとに照合する。Minitest は native 実行ファイルがなくても Ruby 側の固定例を実行できる。

```powershell
$leanSourceRoot = "<Lean 4.37.1 source tree>"
$libcxxInclude = "<matching libc++ headers>"
.\tools\build_level_helpers_native.ps1 -LeanSourceRoot $leanSourceRoot -LibcxxInclude $libcxxInclude
ruby tools/level_helpers_probe.rb
ruby -Itest test/level_helpers_test.rb
```
