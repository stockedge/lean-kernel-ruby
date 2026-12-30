# 同じ定理の公開版と内部版

Lean のモジュール読み込みでは、同じ名前の定理に別々の証明が届くことがあります。カーネルは内部で選んだ証明を検査し、利用側には公開経路で選ばれた証明を見せます。型の宇宙パラメーターも、各宣言が持つ名前を保ったまま照合します。

```mermaid
flowchart LR
  A["公開側の型と証明"] --> C["候補を統合"]
  B["内部側の型と証明"] --> C
  C --> D["内部側の定理を再検査"]
  C --> E["公開側の証明を公開ビューに保存"]
  C --> F["型の宇宙変数を宣言順に対応"]
  D --> G["環境内の照会"]
  E --> H["公開環境の照会"]
```

宣言を読み込んだ環境では `u` や `v` のようなソース名が残ります。衝突候補を比べる際は、宇宙パラメーターを宣言順の共通名に変えて型を比較します。公開用・内部用の型を保存するときは、それぞれの候補を元の名前で復元し、採用する宣言とパラメーター名・順序が完全に一致することを確認します。その後は宇宙変数を置換しません。恒等置換でも `Parameter` の表現が変わる場合があるためです。これにより `level0` や `level1` という実際のソース名も正しく保ちます。型やパラメーター列が本当に異なる場合は、引き続き読み込みを拒否します。

`ruby -Ilib test/module_replay_test.rb -n test_public_and_internal_theorem_views_align_universe_names_by_position` は、パラメーター名 `level1`, `level0` と、型で使う `level0` を含む二つの証明ビューを検査します。[import graph probe](../tools/import_graph_probe.rb) は公式の `List.drop.eq_def` を二つの import 順で確認します。[Lean の直接照会](../tools/import_graph_theorem_views.lean) は `Init.Data.Array.GetLit` を公開、`Init.Data.List.TakeDrop` を非公開で読み込み、実際の `Lean.Environment.find?` と公開ビューの型・証明を比べます。実装は [衝突候補の型変換](../tools/import_conflicts.rb) と [モジュール再検査](../tools/module_replay.rb) にあります.
