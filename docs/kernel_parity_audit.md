# Lean 4.37.1 カーネル監査

[対応表](coverage.md) ｜ [検査経路](replay_path.md) ｜ [宣言の安全性](declaration_safety.md) ｜ [OLean](olean.md)

このページは Lean 4.37.1 の [`src/kernel/*.cpp`](https://github.com/leanprover/lean4/tree/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel) にある機能群を、Ruby 実装と実行できる検査に結び付けます。各行の検査は記載した入力・境界を確かめるもので、C++ ファイル全体の網羅や関数単位の互換性を意味しません。

```mermaid
flowchart LR
  A[Lean 4.37.1 のカーネルソース] --> B[機能群]
  B --> C[Ruby 側の実装]
  C --> D[Ruby の回帰テスト]
  C --> E[記載した場合は Lean との直接比較]
  F[OLean 読み込み・elaboration・実行時環境] -. 別の層 .-> B
```

## C++ 機能群と確認箇所

| 公式ソースの機能群 | Ruby 側 | 実際の確認経路と確認範囲 |
|---|---|---|
| [`expr.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.cpp)、[`abstract.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/abstract.cpp)、[`instantiate.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/instantiate.cpp)、[`replace_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/replace_fn.cpp) の式構築・述語・束縛変数・置換 | [`terms.rb`](../lib/terms.rb)、[`binders.rb`](../lib/binders.rb)、[`expr_public.rb`](../lib/expr_public.rb) | [`expr_public_probe.rb`](../tools/expr_public_probe.rb) と [`expr_public_native_probe.rb`](../tools/expr_public_native_probe.rb) は 12 件の Lean 行と 11 件の C++ `is_arrow` / 注釈除去行を照合する。束縛変数・置換は [`checker_test.rb`](../test/checker_test.rb)、[`context_test.rb`](../test/context_test.rb)、[`expr_traversal_test.rb`](../test/expr_traversal_test.rb) で確認。キャッシュ済み Expr メタ情報フラグは未照合。 |
| [`expr_eq_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp) と式ハッシュを含む [`expr.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.cpp) の構文比較・ハッシュ | [`terms.rb`](../lib/terms.rb)、[`term_index.rb`](../lib/term_index.rb)、[`comparison_cache.rb`](../lib/comparison_cache.rb)、[`expr_hash.rb`](../lib/expr_hash.rb) | [`expr_equality_test.rb`](../test/expr_equality_test.rb)、[`expr_hash_test.rb`](../test/expr_hash_test.rb)、[`expr_equality_probe.rb`](../tools/expr_equality_probe.rb)、[`expr_hash_probe.rb`](../tools/expr_hash_probe.rb)：比較・ハッシュの固定例と Lean 比較。 |
| [`for_each_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/for_each_fn.cpp)、[`instantiate.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/instantiate.cpp)、[`replace_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/replace_fn.cpp) の走査・枝刈り・置換 | [`terms.rb`](../lib/terms.rb) | [`traversal_parity_probe.rb`](../tools/traversal_parity_probe.rb) は Lean API の16ケースと C++ visitor の順序 / binder offset を Ruby と比べる。[回帰テスト](../test/expr_traversal_test.rb) と[図解](expr_traversal.md)に固定範囲を記載。 |
| [`level.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.cpp) の宇宙レベル簡約・代入 | [`levels.rb`](../lib/levels.rb) | [`levels_parity_test.rb`](../test/levels_parity_test.rb)、[`levels_parity_probe.rb`](../tools/levels_parity_probe.rb)、[`level_substitution_test.rb`](../test/level_substitution_test.rb)：正規化・等価性・順序と置換の選んだ例。再帰子の宇宙名は別途 [`recursor_level_audit.rb`](../tools/recursor_level_audit.rb) で Init export の616件を監査。公開ヘルパー全体の照合ではありません。 |
| [`local_ctx.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/local_ctx.cpp) の局所宣言・自由変数文脈 | [`context.rb`](../lib/context.rb)、[`names.rb`](../lib/names.rb) | [`local_context_parity_test.rb`](../test/local_context_parity_test.rb) と [`local_context_slots_probe.rb`](../tools/local_context_slots_probe.rb)：局所定義、ID、slot、Name 木、macro scope を含む17行の選んだ API 境界。focused test は4 tests・12 assertions で成功。 |
| [`declaration.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/declaration.cpp) の宣言種別・metadata | [`environment.rb`](../lib/environment.rb)、[`declaration.rb`](../lib/declaration.rb) | [`builtin_type_test.rb`](../test/builtin_type_test.rb)、[`builtin_type_probe.rb`](../tools/builtin_type_probe.rb)、[`module_replay_test.rb`](../test/module_replay_test.rb)：組み込み宣言と replay metadata の選んだ比較。 |
| [`environment.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp) の環境への宣言追加・衝突 | [`environment.rb`](../lib/environment.rb)、[`declaration.rb`](../lib/declaration.rb) | [`declaration_core_audit_test.rb`](../test/declaration_core_audit_test.rb)、[`declaration_core_audit_probe.rb`](../tools/declaration_core_audit_probe.rb)、[`import_graph_test.rb`](../test/import_graph_test.rb)：安全性・相互宣言・import view の選んだ境界。 |
| [`type_checker.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) の推論・型検査・WHNF・定義的等価性 | [`checker.rb`](../lib/checker.rb)、[`kernel_type_api.rb`](../lib/kernel_type_api.rb)、[`reduction.rb`](../lib/reduction.rb)、[`kernel_reduction_api.rb`](../lib/kernel_reduction_api.rb)、[`delta.rb`](../lib/delta.rb) | [`checker_surface_probe.rb`](../tools/checker_surface_probe.rb) は C++ `check` overload、`is_prop`、`ensure_sort` の15行を比較。[`kernel_reduction_api_probe.rb`](../tools/kernel_reduction_api_probe.rb) は `whnf_core` の cheap flags と `unfold_definition` を含む17行で Lean C++ と照合。[`type_checker_parity_test.rb`](../test/type_checker_parity_test.rb)、[`checker_surface_test.rb`](../test/checker_surface_test.rb)、[`delta_eta_probe.rb`](../tools/delta_eta_probe.rb) は型検査、公開入口、δ/ηの選んだ例を確認。探索戦略・停止性・任意入力全域での同一性は主張しません。[説明](kernel_reduction_api.md)。 |
| [`inductive.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp) の帰納型検査・再帰子生成・計算規則 | [`inductive.rb`](../lib/inductive.rb)、[`recursor.rb`](../lib/recursor.rb)、[`nested.rb`](../lib/nested.rb) | [`inductive_validation_test.rb`](../test/inductive_validation_test.rb)、[`inductive_payload_parity_test.rb`](../test/inductive_payload_parity_test.rb)、[`dependent_projection_matrix_test.rb`](../test/dependent_projection_matrix_test.rb)、[`InductiveValidation.lean`](../tools/InductiveValidation.lean)、[`dependent_projection_matrix_probe.rb`](../tools/dependent_projection_matrix_probe.rb)、[`inductive_whnf_parity_probe.rb`](../tools/inductive_whnf_parity_probe.rb)：拒否境界、診断情報、射影、および再帰子の弱頭正規形8件（構成子、射影を主引数にした例と停止例など）を比較する。[説明](recursor_helpers.md)。公開 recursor helper の K-target / structure eta 全分岐は独立した比較証拠がまだありません。 |
| [`quot.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/quot.cpp) の Quot 判定と簡約規則 | [`quotient.rb`](../lib/quotient.rb) | [`quotient_stuck_test.rb`](../test/quotient_stuck_test.rb)、[`quotient_stuck_probe.rb`](../tools/quotient_stuck_probe.rb)、[`extended_test.rb`](../test/extended_test.rb)：stuck 判定と構成子・持ち上げの選んだ例。 |
| [`init_module.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/init_module.cpp) の各カーネル部品の初期化・終了処理 | Ruby に対応する C++ ランタイムの初期化・終了フックはありません。組み込み宣言の教材用環境は [`prelude.rb`](../lib/prelude.rb)、[`primitives.rb`](../lib/primitives.rb) | [`primitive_validation_test.rb`](../test/primitive_validation_test.rb)、[`primitive_validation_probe.rb`](../tools/primitive_validation_probe.rb)、[`kernel_environment_query_test.rb`](../test/kernel_environment_query_test.rb) は組み込み宣言と環境照会を確認します。これらは `init_module.cpp` の初期化・終了処理を照合する検査ではありません。 |
| [`trace.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/trace.cpp) のトレース設定と出力 | [`trace.rb`](../lib/trace.rb) | [`trace_parity_probe.rb`](../tools/trace_parity_probe.rb) は Lean の `checkTraceOption` と19判定を直接比較。[`trace_native_probe.rb`](../tools/trace_native_probe.rb) は C++ と Ruby の出力を比較し、無効・遅延評価・有効・例外・入れ子の復元を確認。[`trace_test.rb`](../test/trace_test.rb) と[図解](kernel_trace.md)も参照。 |

## 未照合 API の優先順位

ここでの優先度は、次に直接比較を足す順です。公開 API が Ruby に存在しないと断定する表ではありません。表に書いた probe が確認している範囲を越えた部分を、Lean 4.37.1 の公開宣言と実装から分けて記録します。

```mermaid
flowchart TD
  A[優先 1: 受理と拒否に関わる境界] --> B[宇宙パラメータ検査]
  A --> C[Expr のメタ情報フラグ]
  E[優先 2: 簡約と環境追加] --> F[WHNF core と unfold]
  E --> G[宣言追加 check 引数]
  H[優先 3: 補助 API の境界] --> I[局所文脈・走査・再帰子 helper]
```

型検査の公開入口 `check(e, params)` / `check(e)`、`is_prop`、`ensure_sort` は、C++ probe の15行で比較しています（[説明](checker_surface.md)）。ここで残す型検査関連の課題は、探索順や簡約の全分岐など、その固定比較を越える範囲です。以下の表は未解決の意味差を示すものではなく、追加比較が必要な境界を示します。

| 順 | 公式 API と根拠 | 今の確認範囲 | 次に比較する境界 |
|---|---|---|---|
| 1 | [`expr.h` の式キャッシュ述語](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.h#L134-L165)：`has_expr_mvar`、`has_univ_mvar`、`has_fvar`、`has_univ_param`、`get_loose_bvar_range` はノードに保存されたフラグ / 範囲を読む。 | `expr_public_probe.rb` は loose bvar range と指定 index、atomic / have を固定例で比較する。式タグや binders の再帰走査と、Lean のキャッシュ値の一致を別々には示していない。 | `Expr` の各タグについて、式 metavariable・universe metavariable・fvar・universe parameter の有無を、子式・metadata・projection・binder を含めて比較する。キャッシュ計算と API の返値を一緒に記録する。 |
| 1 | [`level.h` / `level.cpp` の universe helper](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.h#L118-L190)：`is_explicit`、`normalizes_to_zero`、`is_lt`、`is_geq` など。 [`get_undef_param`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.cpp#L249-L260) は許可された universe parameter 名との照合を行う。 | 固定 parity probe は正規化・equivalent / geq の関係を対象にする。`get_undef_param` の返す最初の未宣言名、`is_explicit`、`normalizes_to_zero` の各 API を独立に直接比較していない。Ruby 側では宣言検査が `Levels.params` と `has_mvar?` を利用する。 | `max` / `imax` / `succ` を含む値で、宣言済み / 未宣言 / 重複 parameter、zero に正規化される imax、succ offset の明示性を比較する。特に未宣言 parameter の名前と探索順は宣言受理に直結する。 |
| 2 | [`type_checker.h` の `whnf_core` / `unfold_definition`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.h#L164-L168)、[実装](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp#L456-L590)、[`constant_info::has_value`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/declaration.h#L447-L449)：core WHNF は δ 展開をせず、再帰子と射影の主引数の簡約を個別の cheap flag で切り替える。unfold は定数 head の本体を一度展開する。 | [`kernel_reduction_api_probe.rb`](../tools/kernel_reduction_api_probe.rb) が17ケースを Lean 4.37.1 の C++ `type_checker` と照合。通常 / cheap_rec / cheap_proj / 両方、定数・適用・本文のない宣言・宇宙引数の不足 / 適合を含み、直近の単独実行は17行すべて一致。 | 固定 fixture の外側にある任意式・宣言種別と、深さや heartbeat を含む探索全体の一致は未確認。 |
| 2 | [`environment.h` の宣言追加](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.h#L91-L97)：`add(declaration, check = true)` と `add(constant_info)` は異なる追加入口。 | declaration validation / replay は選んだ kind・安全性・import 条件を調べる。公開 C++ overload と `check = false` の意味を横断した直接比較ではない。 | 同じ宣言を checked / unchecked の各入口に通し、後続の lookup / type check まで比較する。信頼境界の差を API ごとに記録する。 |
| 3 | [`local_ctx.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/local_ctx.h#L71-L88) の `find_local_decl` と dead-let 除去付き `mk_lambda` / `mk_pi`、[`for_each_fn.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/for_each_fn.h#L20-L29) の offset 付き / 早期停止可能な走査。 | local context の選んだ ID・局所定義の例と traversal 回帰テストはあるが、dead-let flag の全組合せおよび callback が `false` を返した位置・binder offset を同じ C++ case と照合した一覧はない。 | 局所 let を使う / 使わない binder 化、nested binder offset、metadata / projection 内、最初の callback stop を表にして直接比較する。 |
| 3 | [`inductive.h` の recursor helper](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.h#L11-L50) と [structure eta expansion](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.h#L55-L86)：helper は recursor rule 取得、K-target / structure の主要引数変換を分けて公開する。 | 再帰子、mutual / nested inductive、dependent projection は選んだ固定例で照合する。これらの helper の全分岐を独立に比較した証拠ではない。 | K-target、structure eta、major premise の constructor 直下 / projection / stuck の各分岐を、小さな直交ケースとして確認する。 |

この一覧は失敗や具体的な意味差が見つかったという報告ではなく、公開 API ごとの証拠がまだ薄い箇所の優先順位です。`whnf_core` / `unfold_definition` の固定17ケースは直接比較済みです。優先 1 は受理結果や式の分類に関係するため、低優先の補助 API より先に直接比較します。

## 確認済みの広い実行範囲

コミット `3bdc3c0` では Ruby の全テストが 602 runs・3,185 assertions で失敗・エラー・skip なしでした。過去のコミット `c82dd01` では 581 件・3,103 assertions、`d2d63b9` では 577 件・3,088 assertions、`b058a3d` の検証済み独立作業ツリーでは 570 件・3,031 assertions でそれぞれ失敗なし、`ruby tools/upstream.rb` も終了コード 0 でした。各結果は記載したコミット時点のもので、上表の各ファイルを網羅したという意味ではありません。コミット `2860167` での Init 全体再検査は[対応表](coverage.md#コミット-2860167-での-init-全体再検査)に記載します。

## 残る境界

- C++ とのトレース比較は選んだ出力経路で標準エラー出力も照合します。カーネル外にある `lean_trace` 呼び出し側すべての挙動や、すべてのトレースクラスの出力までは検査していません。
- `type_checker.cpp` の探索順や heartbeat の計数は一部の直接比較と回帰試験がありますが、任意の項に対する公式実装との同一性は未確認です。現在の資源計測境界は [`resources.rb`](../lib/resources.rb) に記載された Ruby 実装です。
- Lean ソースの構文解析と elaboration、任意の Lean 永続環境拡張の実行はこの Ruby カーネル実装の対象外です。OLean を読む経路では公式 loader を使い、対応した宣言を Ruby で再検査します。永続拡張の限界は[拡張の説明](persistent_extensions.md)を参照してください。
- 選んだ Init export の成功、個別 probe の成功、recursor の名前監査は、全 `Std` / `Lean` の再検査や完全な parity を示しません。
