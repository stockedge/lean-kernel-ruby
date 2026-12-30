# 宣言検査から公式モジュールの再検査まで

[図解入門](guide.md) ｜ [実装と検査の対応表](coverage.md) ｜ [OLean の読み書き](olean.md)

一つの宣言を Ruby で登録する道筋と、Lean 公式モジュールを Ruby 側で再検査する道筋を並べます。

```mermaid
flowchart TD
  subgraph RubyDecl["Ruby で宣言を登録"]
    A["add_decl_core"] --> B["宣言の型を infer"]
    B --> C["型と値を必要に応じて whnf"]
    C --> D["推論型と宣言型を defeq で比較"]
    D -->|"一致"| E["環境に登録"]
    D -->|"不一致"| F["登録を拒否"]
    G["Budget"] -. "深さ・処理量・キャンセル" .-> B
    G -.-> C
    G -.-> D
  end

  subgraph Replay["公式モジュールを Ruby で再検査"]
    H["Lean の ModuleEntry export"] --> I["Signature が式と level 名を復元"]
    I --> J["ModuleReplay が依存宣言から順に検査"]
    J --> B
    J --> K["compare_metadata が kind・安全性・生成情報を照合"]
    L["Ruby の宣言を OLean に保存"] --> M["Lean 公式 addDeclCore で再検査"]
  end
```

## Ruby の一宣言

`MiniLean::Checker#add_decl_core` は宣言を環境の枝に検査します。値を持つ定義なら `check` が
値の型を推論し、宣言した型と定義的等価性を調べます。比較や簡約で必要なところだけ
`whnf` を使います。環境への登録は成功した後です。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

checker = MiniLean::Prelude.new
checker = checker.add_decl_core(
  :definition,
  name: "identityNat",
  type: pi(const("Nat"), const("Nat")),
  value: lam(const("Nat"), var(0))
)
```

中心になる実装は [declaration.rb](../lib/declaration.rb)、[checker.rb](../lib/checker.rb)、
[reduction.rb](../lib/reduction.rb)、[kernel_reduction.rb](../lib/kernel_reduction.rb) です。
`whnf` は弱頭までの簡約で、項全体を正規形にする処理ではありません。`defeq` は
[Reduction#equal_terms?](../lib/reduction.rb) から比較キャッシュと簡約を組み合わせます。

`Budget` は再帰深度、内部ステップ、メモリ、キャンセルを管理します。Lean の heartbeat は
Ruby と計数単位が異なり、ランタイム割当由来の値も同じにはなりません。
[heartbeat の比較と限界](heartbeat_accounting.md) を参照してください。

## 公式宣言を replay

`ModuleReplay.export` は指定した Lean モジュールと依存先から `ModuleEntry.lean` が作る JSONL を
読みます。Ruby は宣言の型と本体を復元して依存先から順に検査します。`compare_metadata: true`
では定義の kind、安全性、帰納型・再帰子情報、level parameter 名も照合します。
宇宙パラメータ名は監査対象として保ちますが、型の等価性判定で名前の差を意味の差にする
ものではありません。

確認済みの代表例は Lean 4.37.1 の `Init.Prelude` 2,351 宣言と `Init.Core` 4,493 宣言です。
両 replay は全宣言を処理し、failed / blocked はありませんでした。既存の Init 全体 export に
対する [recursor level 名監査](olean.md#宇宙パラメータ名を保って往復する) は 616 recursor を
照合しました。これは再帰子の level 名の監査であり、Init 全体の証明項再検査や標準ライブラリ
全体の replay を意味しません。

Ruby で作った宣言の OLean 保存は別の経路です。[OLean.lean](../tools/Olean.lean) が保存時に
公式 Lean の `Environment.addDeclCore` を通します。通常の `.olean` 読み込みも公式ローダーに
任せ、Ruby は読み込んだ宣言を replay して環境を再構築します。

## 先に読む場所

1. [checker.rb](../lib/checker.rb) の `check`、`infer`、`kernel_infer_type` を見ます。
2. [reduction.rb](../lib/reduction.rb) の `equal_terms?`、[kernel_reduction.rb](../lib/kernel_reduction.rb) の `whnf` を追います。
3. [resources.rb](../lib/resources.rb) で `Budget` の境界を確認します。
4. [module_replay.rb](../tools/module_replay.rb) と [ModuleEntry.lean](../tools/ModuleEntry.lean) で export と replay を見比べます。
5. [coverage.md](coverage.md) で各機能の比較 probe と既知の差を確認します。
