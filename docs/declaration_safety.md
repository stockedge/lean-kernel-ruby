# 宣言を登録するときの安全性検査

`add_decl_core` は型と本体を検査し、すべて通った場合にだけ新しい環境を返します。失敗した宣言や、相互定義の一部だけが元の環境に残ることはありません。

```mermaid
flowchart TD
  A["Declaration を受け取る"] --> B{"宣言の種類"}
  B -->|"defnDecl"| C["安全性と本体を検査"]
  B -->|"mutualDefnDecl"| D["安全性・宇宙引数・重複名を検査"]
  D --> E["全員の名前を仮登録して本体を検査"]
  C --> F{"全検査が成功?"}
  E --> F
  F -->|"はい"| G["新しい環境を返す"]
  F -->|"いいえ"| H["元の環境を保つ"]
```

Lean 4.37.1 の直接比較では、安全な定義の自己参照は拒否され、unsafe な定義は受理されます。単独の `partial` 定義は本体から自分自身を参照できませんが、`mutualDefnDecl` の partial メンバーは相互ブロック内の名前を参照できます。相互ブロックは空、safe メンバー、重複名、unsafe と partial の混在、宇宙パラメーター列の不一致を拒否します。不正な本体が後のメンバーにあっても、前のメンバーを含めて登録されません。

`DefinitionVal.all` は同じ相互ブロックの名前を記録する注記で、Lean の `Declaration.lean` は「kernel では使わない」と説明しています。比較器では、誤った `all` の値を持つ単独宣言と相互宣言が Lean と Ruby の両方で受理されることを確認します。これは安全性検査の省略を意味せず、各型と本体は通常どおり検査されます。

照合は `ruby tools/declaration_safety_probe.rb` で再実行できます。[Lean probe](../tools/declaration_safety_probe.lean) は `Kernel.Environment.addDeclCore` を直接呼び、[Ruby 比較器](../tools/declaration_safety_probe.rb) は同じ宣言群を `add_decl_core` に渡して受理結果と環境の残り方を照合します。[単体テスト](../test/declaration_safety_probe_test.rb) もこの比較を実行します。
