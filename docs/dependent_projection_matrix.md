# 依存射影と再帰子の公式比較

このprobeはLean 4.37.1の `Kernel.check` / `Kernel.whnf` を呼び、Rubyで同等のExprを組み立てて結果を照合します。射影の型はExprの構造一致と `Kernel.isDefEq` の両方で確認します。拒否が期待される入力は、両側で拒否されることを比較します。

```mermaid
flowchart LR
  A[公式環境で同じ型・式を構築] --> B[Kernel.check / Kernel.whnf]
  C[Ruby Checkerで同じ型・式を構築] --> D[kernel_check / kernel_whnf]
  B --> E[ケース名と結果を比較]
  D --> E
  E --> F{受理値または拒否が一致?}
  F -->|はい| G[ケース成功]
  F -->|いいえ| H[具体的な差分を表示して失敗]
```

| ケース | 入力 | 期待する公式結果 |
|---|---|---|
| `pair_outer_substitution` | 型変数 `A` を含む構造体の第2フィールド | 結果型が外側の `A` に戻る |
| `pair_value` | `MatrixPair.mk Nat 0 7` の値フィールド | `Nat` |
| `dependent_field_substitution` | `MatrixDep A` の証明フィールド | `Eq A x.1 x.1` |
| `prop_data_field` | `Prop` 内の隠れた `Nat` フィールド | 拒否 |
| `prop_proof_field` | 独立した証明だけを持つPropの射影 | `Nat.zero = Nat.zero` |
| `prop_dependent_hidden_data` | 隠れたデータに依存する証明フィールド | 拒否 |
| `pair_out_of_bounds` | 構造体のフィールド数を越える添字 | 拒否 |
| `wrong_subject_type` | 対象の型と射影の型名が異なる | 拒否 |
| `wrong_structure_name` | 違う構造体名を使った射影 | 拒否 |
| `oversized_index` | small Natの範囲を越える射影添字 | 拒否 |
| `nested_recursor` | `List` をフィールドに持つ入れ子帰納型 | `Nat` リテラル42 |
| `mutual_recursor` | 相互帰納型のbase constructor | `Nat.zero` |

## 実行

```powershell
lean tools/DependentProjectionMatrix.lean
ruby tools/dependent_projection_matrix_probe.rb
ruby -Itest test/dependent_projection_matrix_test.rb
```

Lean probeは `import Lean.CoreM` のみを使い、広い `Lean` importは避けます。`PMAT` 行が公式側の結果です。Rubyの単体テストは固定期待値と `.rows` を比較するためLeanのインストールを要求しません。Ruby probeを直接起動したときは、固定期待値を検査してからLeanの出力と比較します。
