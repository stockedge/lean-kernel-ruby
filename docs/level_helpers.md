# Universe level の補助 API

`level.h` / `level.cpp` が公開する宇宙レベル操作を、Lean 4.37.1 の C++ wrapper と Ruby で直接比べます。正規化と等価性の行列に加えて、述語、比較、節の更新、走査、置換まで固定ケースを増やしました。

```mermaid
flowchart TD
  A[Level の木] --> B[述語]
  B --> B1[is_one / has_param / has_mvar]
  B --> B2[is_not_zero / normalizes_to_zero]
  A --> C[比較]
  C --> C1[is_geq: 左が右以上]
  C --> C2[is_geq_core: 正規化済み入力]
  A --> D[子をたどる]
  D --> D1[for_each: 親から先に呼ぶ]
  D --> D2[replace: 置換した節の子には入らない]
  D --> D3[update_succ / update_max: 変わった親を作り直す]
```

`is_geq(left, right)` は「左が右以上」です。Ruby の既存 `leq?(a, b)` は「左が右以下」なので、`is_geq?` は引数を逆にして判定します。`is_geq_core` は公式の契約どおり、正規化済みのレベルを受け取ります。直接比較 wrapper も C++ 呼び出し前に両辺を `normalize` して、この前提を守っています。

`for_each` は preorder で callback を呼びます。callback が `false` を返した節の子は訪れませんが、親の別の枝は続けます。共有 DAG でも出現ごとに callback が呼ばれます。`replace_level_with` も置換 callback を各出現で呼び、値が返った節の子には入りません。変更した祖先は `update_succ` / `update_max` を通して公式 constructor と同じ簡約で作り直します。

## 直接照合

[`level_helpers_probe.rb`](../tools/level_helpers_probe.rb) は `level_helpers_native.cpp` の C++ wrapper と Ruby の出力を43行で比較します。既存の explicitness、zero 判定、offset、未許可 parameter の探索、両 `is_lt` mode に加え、`is_one`、`has_param`、`has_mvar`、`is_not_zero`、向きを含む `is_geq` / 正規化済み `is_geq_core`、`update_succ` / `update_max`、`lparams_to_levels`、枝を止める `for_each`、`replace` を含みます。固定例の範囲での一致で、任意のレベル木すべてを網羅する主張ではありません。

```powershell
$leanSourceRoot = "<Lean 4.37.1 source tree>"
$libcxxInclude = "<matching libc++ headers>"
.\tools\build_level_helpers_native.ps1 -LeanSourceRoot $leanSourceRoot -LibcxxInclude $libcxxInclude
ruby tools/level_helpers_probe.rb
ruby -Itest test/level_helpers_test.rb
```
