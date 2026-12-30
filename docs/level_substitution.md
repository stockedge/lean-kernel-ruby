# 宇宙レベルの代入と正規化

宇宙変数への代入では、代入元の式をそのまま差し込みます。差し込んだ式の中に別の代入対象があっても、その場で二度目の置換はしません。その後、変更された `max` と `imax` を作り直します。特に `imax` は右辺が正かどうかで意味が変わるため、元のノードを残さず、置換後の子から `level.cpp` の `mk_imax` で組み立てます。

```text
元の宇宙式                       同時代入 u := v, v := succ u
      imax u v          ───────▶        imax v (succ u)
                                            │
                          右辺は必ず正 ────┘
                                            ▼
                                      max v (succ u)
```

`succ` の加算分は置換後も保たれます。たとえば `succ (succ (imax u v))` に `v := 0` を代入すると、内側の `imax` は 0 になり、式全体は 2 になります。

## 検証

`tools/LevelsParity.lean` は7個の式と5通りの同時代入から35行を出力します。C++ 側では `level.cpp` の `instantiate` を直接呼び、Ruby の置換結果と構造を比較します。さらに各結果の Ruby 正規形を公式 C++ `level.cpp` の正規形と照合します。置換値どうしが代入対象を参照する行も含めています。Lean の高水準 `Level.instantiateParams` も別の参考値として記録します。

```powershell
$leanSourceRoot = "<Lean 4.37.1 source tree>"
$libcxxInclude = "<matching libc++ headers>"
.\tools\build_levels_native.ps1 -LeanSourceRoot $leanSourceRoot -LibcxxInclude $libcxxInclude
ruby tools/levels_parity_probe.rb
ruby -Itest test/level_substitution_test.rb
```

公式 C++ `level.cpp` が比較基準です。高水準 `Level.instantiateParams` は `mkLevelMax'` などの簡約を使い、C++ カーネルの `instantiate` は `level.cpp` の `mk_max` / `mk_imax` を使います。そのため同じ入力でも木の形が異なる場合があります。この差は参考値として出力します。高水準 `Level.normalize` と C++ `normalize` も一部の生 `imax` で異なる木を返します。Ruby の比較対象には C++ 側の出力を使います。
