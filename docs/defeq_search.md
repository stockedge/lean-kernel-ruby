# 定義的等しさの探索順と射影

Lean 4.37.1 の `type_checker.cpp` は、式を最初から全部展開せず、安い判定から順に進みます。特に片側だけが定義なら、もう片側が射影である場合に射影を先に簡約してから定義を開きます。同じ射影同士なら、射影対象を遅延 δ 簡約し、最後に取り出したフィールドを比較します。

```mermaid
flowchart TD
  A[左右の式] --> B[quick comparison]
  B -->|未確定| C[cheap WHNF]
  C -->|未確定| D{δ 展開できる側}
  D -->|片側が定義、他方が射影適用| E[射影を先に簡約]
  D -->|同じ射影| F[対象を遅延 δ 簡約]
  D -->|通常の定義| G[優先度に従って一方ずつ展開]
  E --> H[簡約後に再比較]
  F --> I[構成子なら対応フィールドを比較]
  G --> H
  I --> H
  H --> J[一致 / 不一致]
```

実装上の根拠は [`type_checker.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) の `lazy_delta_reduction_step`（973–1030行）、`lazy_delta_proj_reduction`（1091行以降）、`is_def_eq_core`（1139行以降）です。射影を先に試す箇所は `try_unfold_proj_app`（957–964行）です。Ruby は [`delta.rb`](../lib/delta.rb) の `unfold_pair` と `matching_projections?`、[`reduction.rb`](../lib/reduction.rb) の `compare_once` に対応する経路を持ちます。

## 直接比較した例

[`kernel_reduction_api_probe.rb`](../tools/kernel_reduction_api_probe.rb) は C++ の `type_checker::is_def_eq` を直接呼び、Ruby の同じ名前付き fixture と7件を比較します。確認した入力は、別名を介した射影とフィールド値、別名と構成子の射影、同じ値を持つ二つの別名、フィールド不一致、二つの異なるフィールドの値、一つのペアから得た異なる射影同士です。7件すべてで結果が一致しました。WHNF core と一段展開の既存17件も同じ実行で一致します。

```powershell
ruby -Ilib tools/kernel_reduction_api_probe.rb
```

Ruby 側には同じ入口を確認する回帰テストがあります。

```powershell
ruby -Itest test/delta_test.rb --name '/lazy_delta_compares_alias_and_constructor_projections_in_both_directions/'
```

この固定 fixture で探索順と射影の選んだ境界を照合しました。任意の式、全ての定義優先度、深さや heartbeat の計数について、Lean との同一性を示すものではありません。
