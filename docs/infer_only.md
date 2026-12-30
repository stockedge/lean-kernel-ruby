# infer-only 型推論

`kernel_infer_type` は式の型を返しますが、入力式全体の型正しさを保証しません。Lean 4.37.1 の C++ `type_checker::infer` は `infer_type_core(e, true)` を呼び、通常検査と分けて結果を作ります。

```mermaid
flowchart TD
  A["式 e"] --> B{"infer-only の形"}
  B -->|App| C["関数型から引数を代入\n引数の型は比較しない"]
  B -->|λ| D["引数型を束縛\nSort 検査を省き本体の型を推論"]
  B -->|Π| E["各引数型と本体型を Sort と照合"]
  B -->|let| F["型と値を局所定義に置き\n宣言型・値の照合を省く"]
  B -->|mdata| G["注釈を外して本体を推論"]
  B -->|projection| H["対象型・構造体・Prop 消去を検査"]
  C --> I["推論した型を返す"]
  D --> I
  E --> I
  F --> I
  G --> I
  H --> I
```

Ruby は [known_type](../lib/reduction.rb) と [infer_chain](../lib/checker.rb) で同じ経路を実装します。型推論専用のキャッシュを通常の `infer` と分け、返す型の構文には束縛名と binder annotation を残します。結果型が let 束縛に依存するときはその let も残し、依存しない束縛は除きます。メタデータは結果の型に付けません。

たとえば `f : T → T` に `u : U`（`U` と `T` は異なる型）を渡した `f u` は、infer-only では `T` を返します。通常の `kernel_check` は引数の型を比べて拒否します。λ の引数型も infer-only では Sort か調べませんが、Π の引数型は引き続き Sort である必要があります。

[Ruby 回帰テスト](../test/infer_only_test.rb) は、誤った適用・λ 引数・let 値、Π の domain、メタデータ、binder annotation と未宣言 universe を確認します。[C++ infer parity probe](../tools/type_checker_infer_parity_probe.rb) は公式側と Ruby 側が同等の入力・期待型をそれぞれ構築して結果コードを出し、その列を照合します。既存の [declaration probe](../tools/type_checker_parity_probe.rb) は `Environment.addDeclCore` による宣言検査だけを比べ、infer-only の戻り値は測定しません。

公式実装は Lean 4.37.1 の [src/kernel/type_checker.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) の `infer_lambda`, `infer_pi`, `infer_app`, `infer_let`, `infer_type_core` を参照してください。
