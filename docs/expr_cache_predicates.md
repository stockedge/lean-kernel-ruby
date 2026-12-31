# 式ノードのキャッシュ済み判定

Lean 4.37.1 の `Expr.Data` には、式 metavariable、universe metavariable、free variable、universe parameter の有無と、loose bound variable の範囲が保存されています。C++ の `kernel/expr.h` はこの値を返す公開関数を用意し、`expr.cpp` 側で Lean 実装との一致も assertion で確かめます。[データと公開関数](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.h#L134-L165)、[C++ 側の照合](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.cpp#L77-L95)。

```mermaid
flowchart TD
  A[Expr root] --> B{Expr tag}
  B -->|mvar / fvar| C[式 metavariable / free variable の旗]
  B -->|sort / const| D[universe level を調べる]
  B -->|app / binder / let| E[式の子をたどる]
  B -->|mdata / proj| F[本体 / 対象をたどる]
  E --> G[子の旗を引き継ぐ]
  F --> G
  D --> H[universe metavariable / parameter の旗]
  E --> I[束縛深さを反映して loose bvar range を合成]
  F --> I
  G --> J[Expr.Data に保存]
  H --> J
  I --> J
```

式 metavariable と universe metavariable は別の旗です。`has_mvar?` は両方をまとめた判定として提供します。universe parameter は `sort` の level と `const` の level list から検査します。`λ`、`Π`、`let` では、本体に入るときだけ束縛深さを一段増やして loose bvar range を計算します。metadata の payload は式の子ではなく、metadata に包まれた式が対象です。projection は projected expression をたどります。

Ruby の [`ExprPublic`](../lib/expr_public.rb) は `has_expr_mvar?`、`has_univ_mvar?`、`has_fvar?`、`has_univ_param?`、`has_mvar?` を公開します。`loose_bvar_range` は式グラフを反復的に調べ、metadata、projection、全 binder 子式を含めます。

## 直接比較

[`expr_public_native_probe.rb`](../tools/expr_public_native_probe.rb) は Lean 4.37.1 の `Expr.Data` と C++ `expr.cpp` の各キャッシュ判定を照合し、Ruby の署名とも比較します。各 Expr tag の代表例に加え、式 metavariable と free variable の混在、universe の `max` / `imax` / `succ`、metadata、projection、binder、let、loose bvar を含む15個のキャッシュ署名を比較します。既存の arrow / type annotation 例と合わせて26判定です。

```powershell
ruby tools/expr_public_native_probe.rb
ruby -Itest test/expr_public_test.rb
```

テストは7件・48 assertions で成功しました。これは固定した式例に対する比較で、任意の Expr 入力全体の形式検証ではありません。
