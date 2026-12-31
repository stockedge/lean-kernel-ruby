# WHNF core と定義の展開

Lean 4.37.1 の `type_checker.h` は `whnf_core(e, cheap_rec, cheap_proj)` と `unfold_definition(e)` を公開します。`whnf_core` は δ 展開をせず、β・ζ・再帰子・射影などの head reduction を行います。`cheap_rec` は再帰子の主引数、`cheap_proj` は射影対象を正規化するときに、通常の WHNF を使わず core reduction だけで止めます。通常の `whnf` は core reduction の後で定義を展開し、再び簡約します。[型検査器の宣言](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.h#L164-L168)、[`whnf_core` と再帰子・射影の実装](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp#L381-L537)

```mermaid
flowchart TD
  A[式] --> B[WHNF core]
  B --> C[β・ζ・再帰子・射影]
  C --> D{再帰子の主引数か射影対象?}
  D -->|通常| E[通常の WHNF まで正規化]
  D -->|cheap_rec / cheap_proj| F[δ 展開せず停止]
  B --> G[定数の定義は開かない]
  H[通常の WHNF] --> B
  H --> I{head に展開できる定義がある?}
  I -->|ある| J[定義を一段開き、引数を戻す]
  J --> B
  I -->|ない| K[結果を返す]
  L[unfold_definition] --> M[定数 head だけを一段展開]
  M --> N[引数をそのまま戻す]
```

Ruby では `kernel_whnf_core(term, ctx = [], cheap_rec: false, cheap_proj: false)` が core だけの入口、`kernel_whnf` が通常の WHNF です。`unfold_definition(term, ctx = [])` は定数または定数 head の適用を一度だけ開きます。引数には再簡約をかけず、展開対象がなければ `nil` を返します。宇宙引数の個数が合わない定数、body のない opaque 宣言、定数 head でない式も `nil` です。Lean の `unfold_definition_core` は定理と定義を値付き宣言として扱い、opaque 宣言は既定では展開対象に含めません。[定義展開の実装](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp#L553-L590)、[`constant_info::has_value`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/declaration.h#L447-L449)

`ruby -Itest test/kernel_reduction_api_test.rb` は δ 展開の有無、適用引数を保持する一段展開、opaque と定理、宇宙引数の個数、再帰子と射影の各 cheap flag を確認します。[`kernel_reduction_api_probe.rb`](../tools/kernel_reduction_api_probe.rb) は WHNF core / 一段展開17件と、C++ `type_checker::is_def_eq` による遅延 δ・射影比較7件を Lean 4.37.1 と直接照合します。数値 `5` の WHNF 射影ケースでは、Lean が OLean に保存した `OfNat.ofNat Nat 5 (instOfNatNat 5)` の式を比較用にも使います。Ruby の検査項も同じ構造で組み立て、表示上の数値と内部 Expr の違いを混同しないようにしています。ビルド方法は [`build_kernel_reduction_native.ps1`](../tools/build_kernel_reduction_native.ps1) を参照してください。探索順の説明と確認範囲は[定義的等しさの探索順と射影](defeq_search.md)を参照してください。この比較は固定した fixture と24入力に限ります。
