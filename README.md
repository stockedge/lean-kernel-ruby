# Ruby で読む Lean 4 のカーネル

`fun (A : Type) (x : A) => x` に `Nat` と `7` を渡すと、なぜ答えの型まで分かるのか。
Ruby の配列とパターンマッチで、証明項を検査する仕組みを追う教材です。

**[図解で読む実装ガイド](docs/guide.md)** ・ [公式テストの再現手順](docs/tests.md) ・ [Lean 公式の型理論解説](https://lean-lang.org/doc/reference/latest/The-Type-System/)

```mermaid
flowchart LR
  A["Lean のソース"] --> B["Lean 4 が暗黙引数を補い、証明項を生成"]
  B --> C["Export.lean が JSON に変換"]
  C --> D["Ruby の Checker"]
  E["Ruby で組み立てた項"] --> D
  D --> F["推論した型と宣言した型を比較"]
  F --> G["一致すれば登録"]
  F --> H["不一致なら例外"]
```

## まず Ruby だけで動かす

Ruby 3.2 以上を想定。動作確認には Ruby 4.0.10 を使いました。テストには minitest が必要です。

```sh
ruby tools/demo.rb
gem install minitest
ruby test/checker_test.rb
```

デモでは各項の構造、型、計算結果を順に表示します。最後の `type` は `["const", "Nat", []]`、`whnf` は `["nat", 7]` になります。

| 読む順序 | ファイル | 着目点 |
|---|---|---|
| 1 | [tools/demo.rb](tools/demo.rb) | 型も引数に渡せる |
| 2 | [lib/terms.rb](lib/terms.rb) | 変数の番号と置換 |
| 3 | [lib/checker.rb](lib/checker.rb) | 型推論と宣言の登録 |
| 4 | [lib/reduction.rb](lib/reduction.rb) | 計算すると一致する項 |
| 5 | [lib/prelude.rb](lib/prelude.rb) | 等式・部分型・自然数の型宣言 |
| 6 | [test/checker_test.rb](test/checker_test.rb) | 受理と拒否の境界 |

## 実装範囲

Lean 4 の一部を学ぶための小さな再実装です。具体的な宇宙レベル、依存関数、let、定数、β・δ・ζ 簡約、関数 η、証明無関係性、自然数の加算と限定した再帰子を扱います。

任意の Lean ファイルを直接実行する機能、一般の帰納型の登録・正値性検査、商型、構造体の射影、記号的な宇宙制約、タクティクの実装はありません。定数の型と変換規則を一部信頼します。外部の証明の安全性を保証する用途には使えません。

## ライセンス

独自コードと教材は [0BSD](LICENSE) です。取得する Lean 公式テストはリポジトリに同梱しません。[上流のライセンス](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/LICENSE)をご確認ください。
