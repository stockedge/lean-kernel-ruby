# 帰納型の判定境界

[実装と検査の対応表](coverage.md) ｜ [テスト一覧](tests.md)

`tools/InductiveValidation.lean` は生の `Declaration.inductDecl` を Lean 4.37.1 の `Kernel.Environment.addDeclCore` に渡す。単独probe `ruby tools/inductive_validation_probe.rb` は同じ型木を Ruby でも作り、受理・拒否と宣言名の衝突を照合する。このコマンドはLeanを起動する。`test/inductive_validation_test.rb` はRubyだけで動き、固定した期待値を検査する。したがって `test/all.rb` から公式probeは起動しない。

## 比較した判定

| 入力 | Lean | Ruby | 確認した境界 |
|---|---|---|---|
| 再帰型を関数引数に置く | 拒否 | 拒否 | 厳密正値性 |
| `List T` をフィールドに置く | 受理 | 受理 | 正値な入れ子 |
| 共通パラメータを `Nat` に変えて再帰出現させる | 拒否 | 拒否 | 一様パラメータ |
| mutual family 間で constructor 名を共有する | 重複名 | 重複名 | constructor 名の一意性 |
| constructor が別 family を返す | 拒否 | 拒否 | 戻り値の所有 family |
| constructor 名に生成 recursor 名を使う | 重複名 | 重複名 | 生成名との衝突 |
| `I (tag (I n)) → I n`（`I : Nat → Sort 1`, `tag : Sort 1 → Nat`） | 拒否 | 拒否 | issue #2125 相当。再帰先の index 内の自己参照。公式理由は `contains a non valid occurrence` |
| `I n → I n` | 受理 | 受理 | 同じ index への通常の再帰 |
| `unsafe` 宣言で非正値な再帰を置く | 受理 | 受理 | unsafe による正値性検査の省略 |

この比較範囲では公式と Ruby の判定差は見つからなかったため、`lib/inductive.rb` と `lib/nested.rb` の実装変更は行っていない。名前衝突を含む不正宣言、index 内の再帰出現の拒否、unsafe の受理を今後の変更で崩さないよう、Ruby固定期待値テストと、独立して実行するLean公式probeを用意した。

```mermaid
flowchart TD
  A[生の帰納型宣言] --> B[Lean addDeclCore]
  A --> C[Ruby inductive]
  B --> D{正値性・一様性・戻り値・index・名前}
  C --> E{同じ判定項目}
  D --> F[受理・拒否を記録]
  E --> G[受理・拒否を記録]
  F --> H{出力を比較}
  G --> H
  H -->|一致| I[回帰テスト成功]
  H -->|不一致| J[probe が失敗]
```

```powershell
ruby -Itest test/inductive_validation_test.rb
```

Lean 4.37.1 との比較はテストスイートから独立して実行する。

```powershell
ruby tools/inductive_validation_probe.rb
```
