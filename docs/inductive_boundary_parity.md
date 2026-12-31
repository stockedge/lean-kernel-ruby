# 帰納型宣言の境界ケース

パラメータ・添字・宇宙レベル・コンストラクタの形を組み合わせた宣言を、Lean 4.37.1 の `Environment.addDeclCore` と Ruby の `add_decl_core` で直接比較します。26ケースには、依存する二つのパラメータと添字、異なる添字数を持つ相互帰納型、相互参照、`List` を通る正の入れ子出現、関数引数内の負の出現、再帰型を含む結果添字、宣言されていない universe parameter を含めました。宇宙制約では高い universe の field、Prop の例外、`imax u 0` の例外、再帰 occurrence の universe 不一致も確認します。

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

## 公式側の判定順

`inductive.cpp` の [`is_valid_ind_app`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp#L369-L388) は head、引数数、全パラメータ、各添字に相互帰納型が出ないことを確認します。[`check_positivity`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp#L423-L435) は弱頭簡約した型を見て、Π の domain に再帰型があれば拒否し、codomain を開いて続けます。constructor field の universe は同ファイルの [`check_constructors`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp#L443-L481) が family result level 以下か確認し、result level が `normalizes_to_zero` なら例外として受理します。Ruby の対応箇所は [`family_use` / `check_positivity` / `analyze_branch`](../lib/inductive.rb) です。

```mermaid
flowchart LR
  A[constructor result] --> B[family head と universe levels]
  B --> C[parameters が同じか]
  C --> D[indices に再帰型がないか]
  E[field type] --> F[Π domain の再帰 occurrence]
  F -->|あれば拒否| X[invalid]
  F -->|なければ| G[Π codomain を開く]
  G --> H[valid family application]
  I[field universe] --> J[result level 以下か]
  J -->|zero normalizes| K[高い field も許可]
  J -->|超える| X
```

この行列では Lean と Ruby の受理・拒否が全26ケースで一致しました。今回追加した5ケースもすべて一致し、実装差は見つかっていません。これは調べた境界の結果であり、帰納型検査全体の同値性を主張するものではありません。
