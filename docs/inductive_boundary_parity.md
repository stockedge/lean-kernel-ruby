# 帰納型宣言の境界ケース

パラメータ・添字・宇宙レベル・コンストラクタの形を組み合わせた宣言を、Lean 4.37.1 の `Environment.addDeclCore` と Ruby の `add_decl_core` で直接比較します。21ケースには、依存する二つのパラメータと添字、異なる添字数を持つ相互帰納型、相互参照、`List` を通る正の入れ子出現、関数引数内の負の出現、宣言されていない universe parameter を含めました。

```mermaid
flowchart TD
    A[帰納型ヘッダー] --> B[パラメータ数と一様性]
    B --> C[依存パラメータと添字の型]
    C --> D[familyごとの universe level]
    D --> E[コンストラクタの結果型]
    E --> F[直接・入れ子・相互再帰の出現]
    F --> G{すべての制約を満たすか}
    G -->|はい| H[宣言を登録]
    G -->|いいえ| I[宣言を拒否]
```

Lean との直接比較を実行するには `ruby tools/inductive_boundary_parity_probe.rb` を使います。Ruby 側だけの固定回帰は `ruby test/inductive_boundary_parity_test.rb` で実行でき、事前ビルド済みの Lean 実行ファイルを必要としません。

この行列では Lean と Ruby の受理・拒否が全21ケースで一致しました。これは調べた境界の結果であり、帰納型検査全体の同値性を主張するものではありません。
