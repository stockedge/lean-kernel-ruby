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
| [`expr.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.cpp)、[`abstract.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/abstract.cpp)、[`instantiate.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/instantiate.cpp)、[`replace_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/replace_fn.cpp) の式構築・束縛変数・置換 | [`terms.rb`](../lib/terms.rb)、[`binders.rb`](../lib/binders.rb) | [`checker_test.rb`](../test/checker_test.rb)、[`context_test.rb`](../test/context_test.rb)、[`local_context_parity_probe.rb`](../tools/local_context_parity_probe.rb)：束縛変数、置換、自由変数と局所定義の選んだ例。 |
| [`expr_eq_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp) と [`for_each_fn.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/for_each_fn.cpp) の構文比較・走査 | [`terms.rb`](../lib/terms.rb)、[`term_index.rb`](../lib/term_index.rb)、[`comparison_cache.rb`](../lib/comparison_cache.rb)、[`expr_hash.rb`](../lib/expr_hash.rb) | [`expr_equality_test.rb`](../test/expr_equality_test.rb)、[`expr_hash_test.rb`](../test/expr_hash_test.rb)、[`expr_equality_probe.rb`](../tools/expr_equality_probe.rb)、[`expr_hash_probe.rb`](../tools/expr_hash_probe.rb)：比較・ハッシュの固定例と Lean 比較。一般の走査 API の全挙動は個別に照合していません。 |
| [`level.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.cpp) の宇宙レベル簡約・代入 | [`levels.rb`](../lib/levels.rb) | [`levels_parity_test.rb`](../test/levels_parity_test.rb)、[`levels_parity_probe.rb`](../tools/levels_parity_probe.rb)、[`level_substitution_test.rb`](../test/level_substitution_test.rb)：対象レベル式と置換例。再帰子の宇宙名は別途 [`recursor_level_audit.rb`](../tools/recursor_level_audit.rb) で Init export の616件を監査。 |
| [`local_ctx.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/local_ctx.cpp) の局所宣言・自由変数文脈 | [`context.rb`](../lib/context.rb) | [`local_context_parity_test.rb`](../test/local_context_parity_test.rb) と [`local_context_parity_probe.rb`](../tools/local_context_parity_probe.rb)：局所定義、ID、無効な参照の選んだ API 境界。 |
| [`declaration.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/declaration.cpp) の宣言種別・metadata | [`environment.rb`](../lib/environment.rb)、[`declaration.rb`](../lib/declaration.rb) | [`builtin_type_test.rb`](../test/builtin_type_test.rb)、[`builtin_type_probe.rb`](../tools/builtin_type_probe.rb)、[`module_replay_test.rb`](../test/module_replay_test.rb)：組み込み宣言と replay metadata の選んだ比較。 |
| [`environment.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/environment.cpp) の環境への宣言追加・衝突 | [`environment.rb`](../lib/environment.rb)、[`declaration.rb`](../lib/declaration.rb) | [`declaration_core_audit_test.rb`](../test/declaration_core_audit_test.rb)、[`declaration_core_audit_probe.rb`](../tools/declaration_core_audit_probe.rb)、[`import_graph_test.rb`](../test/import_graph_test.rb)：安全性・相互宣言・import view の選んだ境界。 |
| [`type_checker.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) の推論・型検査・WHNF・定義的等価性 | [`checker.rb`](../lib/checker.rb)、[`reduction.rb`](../lib/reduction.rb)、[`delta.rb`](../lib/delta.rb) | [`type_checker_parity_test.rb`](../test/type_checker_parity_test.rb)、[`delta_eta_test.rb`](../test/delta_eta_test.rb)、[`delta_heartbeat_test.rb`](../test/delta_heartbeat_test.rb)、[`type_checker_parity_probe.rb`](../tools/type_checker_parity_probe.rb)、[`delta_eta_probe.rb`](../tools/delta_eta_probe.rb)：型検査・δ/η・一部計数境界。等価性探索戦略と全停止性は同一とは主張しません。 |
| [`inductive.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp) の帰納型検査・再帰子生成・計算規則 | [`inductive.rb`](../lib/inductive.rb)、[`recursor.rb`](../lib/recursor.rb)、[`nested.rb`](../lib/nested.rb) | [`inductive_validation_test.rb`](../test/inductive_validation_test.rb)、[`inductive_payload_parity_test.rb`](../test/inductive_payload_parity_test.rb)、[`dependent_projection_matrix_test.rb`](../test/dependent_projection_matrix_test.rb)、[`InductiveValidation.lean`](../tools/InductiveValidation.lean)、[`dependent_projection_matrix_probe.rb`](../tools/dependent_projection_matrix_probe.rb)：拒否境界、診断情報、射影などの選んだ例。 |
| [`quot.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/quot.cpp) の Quot 判定と簡約規則 | [`quotient.rb`](../lib/quotient.rb) | [`quotient_stuck_test.rb`](../test/quotient_stuck_test.rb)、[`quotient_stuck_probe.rb`](../tools/quotient_stuck_probe.rb)、[`extended_test.rb`](../test/extended_test.rb)：stuck 判定と構成子・持ち上げの選んだ例。 |
| [`init_module.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/init_module.cpp) の各カーネル部品の初期化・終了処理 | Ruby に対応する C++ ランタイムの初期化・終了フックはありません。組み込み宣言の教材用環境は [`prelude.rb`](../lib/prelude.rb)、[`primitives.rb`](../lib/primitives.rb) | [`primitive_validation_test.rb`](../test/primitive_validation_test.rb)、[`primitive_validation_probe.rb`](../tools/primitive_validation_probe.rb)、[`kernel_environment_query_test.rb`](../test/kernel_environment_query_test.rb) は組み込み宣言と環境照会を確認します。これらは `init_module.cpp` の初期化・終了処理を照合する検査ではありません。 |
| [`trace.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/trace.cpp) のトレース設定と出力 | [`trace.rb`](../lib/trace.rb) | [`trace_parity_probe.rb`](../tools/trace_parity_probe.rb) は Lean の `checkTraceOption` と19判定を直接比較。[`trace_native_probe.rb`](../tools/trace_native_probe.rb) は C++ と Ruby の出力を比較し、無効・遅延評価・有効・例外・入れ子の復元を確認。[`trace_test.rb`](../test/trace_test.rb) と[図解](kernel_trace.md)も参照。 |

## 確認済みの広い実行範囲

コミット `c82dd01` では Ruby の全テストが 581 件・3,103 assertion で失敗・エラー・skip なしでした。過去のコミット `d2d63b9` では 577 件・3,088 assertion で失敗なし、`b058a3d` の検証済み独立作業ツリーでは 570 件・3,031 assertion で失敗なし、`ruby tools/upstream.rb` も終了コード 0 でした。各結果は記載したコミット時点のもので、上表の各ファイルを網羅したという意味ではありません。コミット `2860167` での Init 全体再検査は[対応表](coverage.md#コミット-2860167-での-init-全体再検査)に記載します。 |

## 残る境界

- C++ とのトレース比較は選んだ出力経路で標準エラー出力も照合します。カーネル外にある `lean_trace` 呼び出し側すべての挙動や、すべてのトレースクラスの出力までは検査していません。
- `type_checker.cpp` の探索順や heartbeat の計数は一部の直接比較と回帰試験がありますが、任意の項に対する公式実装との同一性は未確認です。現在の資源計測境界は [`resources.rb`](../lib/resources.rb) に記載された Ruby 実装です。
- Lean ソースの構文解析と elaboration、任意の Lean 永続環境拡張の実行はこの Ruby カーネル実装の対象外です。OLean を読む経路では公式 loader を使い、対応した宣言を Ruby で再検査します。永続拡張の限界は[拡張の説明](persistent_extensions.md)を参照してください。
- 選んだ Init export の成功、個別 probe の成功、recursor の名前監査は、全 `Std` / `Lean` の再検査や完全な parity を示しません。
