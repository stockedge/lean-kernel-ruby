# 環境にある宣言の種別を調べる

Lean 4.37.1 の `Lean.Environment.isConstructor` と `Lean.Environment.isSafeDefinition` は、環境に登録された `ConstantInfo` を調べる公開照会です。Ruby では `constructor?` と `safe_definition?` が同じ分類を返します。

```mermaid
flowchart LR
  A["名前"] --> B["環境から定数情報を検索"]
  B --> C["constructor? : kind が constructor"]
  B --> D["safe_definition? : kind が definition かつ safety が safe"]
```

`constructor?` は構成子以外と未登録名で `false` を返します。`safe_definition?` は通常の安全な定義だけを `true` とし、公理、構成子、再帰子、定理、不透明宣言、unsafe 定義、partial 定義、未登録名では `false` です。

照合は `ruby tools/kernel_environment_query_probe.rb` で再実行できます。[Lean 側の probe](../tools/kernel_environment_query_probe.lean) が出すラベル付き結果を [Ruby の比較器](../tools/kernel_environment_query_probe.rb) が読み、各真偽値を独立した Ruby 環境の結果と比べます。公式版の構成子照会は4件、安全な定義照会は11件で一致します。比較対象には公理、opaque、unsafe、partial、定理、未登録名を含めています。[単体テスト](../test/kernel_environment_query_test.rb) でも各分類を確認します。

この照会は渡された名前をその環境で検索します。Lean の `private` 宣言は内部名で登録されるため、ソース上の短い名前をそのまま渡すと未登録名として `false` になり、内部名を渡すと `true` になります。照合器は両方を確認します。Ruby の `find_constant` も環境内の名前だけを検索します。モジュールから利用できる宣言だけを調べたい場合は、出所・公開範囲を扱う `find_exported_constant` を使い分けます。
