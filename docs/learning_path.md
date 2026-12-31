# 学習ロードマップ

Ruby で型検査カーネルを読み、少しずつ入力方法を広げる順序です。Ruby 3.2 以上と minitest が前提です。最初は構文木を直接書き、最後に名前付き構文を parser から渡します。

```mermaid
flowchart TD
  A["1. demo: 項・型・簡約"] --> B["2. tactic: 証明候補を組み立てる"]
  B --> C["3. trace: 実際の推論と簡約を観察"]
  C --> D["4. elaboration: 名前を de Bruijn 項へ"]
  D --> E["5. parser / REPL: 表面構文から実行"]
  E --> F["実験: 例を変えて checker で再検査"]
```

## 1. 項と checker を動かす

```sh
ruby tools/demo.rb
ruby test/checker_test.rb
```

出力の項、推論された型、`whnf` の結果を見比べます。`lib/terms.rb` の `var(0)` と `lib/checker.rb` の `infer` を読むと、配列の項がどう検査されるか追えます。

## 2. tactic で証明候補を作る

```sh
ruby examples/ruby_tactics.rb
ruby test/tactics_test.rb
```

[`ruby_tactics.md`](ruby_tactics.md) の恒等関数を読み、`assumption` が返す項を別の式に置き換えて拒否されることを確かめます。tactic の成功は証明の根拠ではなく、完成した項を checker が検査します。

## 3. 推論と簡約を観察する

```sh
ruby examples/learning_trace.rb
ruby -Itest test/learning_trace_test.rb
```

[`learning_trace.md`](learning_trace.md) の `with_learning_trace` は記録を明示したブロックに限定します。`infer` の子呼び出しと、自然数加算が実際に `5` へ変わる簡約段階を構造化イベントと日本語の木で読みます。

## 4. 名前付き構文を kernel 項にする

```sh
ruby examples/elaboration.rb
ruby test/elaboration_test.rb
```

[`learning_elaboration.md`](learning_elaboration.md) で `[:name, "x"]` が局所束縛位置に応じて `var(0)` などに変わる様子を確認します。暗黙引数を推論した後も、完成した項は checker に渡されます。

## 5. parser と REPL で小さな実験をする

```sh
ruby examples/learning_repl.rb
ruby test/learning_repl_test.rb
```

REPL 起動後に `#check fun (x : Nat) => x` や `#reduce 12` を入力します。[parser と REPL の使い方](learning_parser_repl.md) に受け付ける構文と範囲を記載しています。

証明 script も REPL で試せます。

```text
#prove forall (A : Type) (x : A), A := by intro A; intro x; assumption
```

[`repl_proof.md`](repl_proof.md) で `intro`、`assumption x`、登録済み tactic と公式 Lean の検証状態を確認できます。

[`learning_repl_ja.md`](learning_repl_ja.md) では `#reduce` の再帰的な範囲と `#whnf` の頭部簡約を比べられます。標準入力 transcript は `examples/elaboration_transcript.in` にあります。

## 実験と信頼境界

変更を試す手順は[実験ガイド](learning_experiments.md)を参照してください。基本は例を一つ変更し、対象 test を実行し、必要なら `checker.check` で候補項を再検査します。

証明無関係性を切り替えた checker の実験は [`proof_irrelevance_experiment.md`](proof_irrelevance_experiment.md) と [`examples/proof_irrelevance_experiment.rb`](../examples/proof_irrelevance_experiment.rb) にあります。Ruby だけの比較には Ruby と minitest が必要です。example は最後に公式 Lean 4.37.1 を `PATH` から起動するため、その実行には Lean も必要です。

```mermaid
flowchart LR
  A["表面構文 / tactic"] --> B["候補の kernel 項"]
  B --> C{"Checker が型検査"}
  C -->|受理| D["この checker の検査結果"]
  C -->|拒否| E["MiniLean::Error"]
  F["trusted import / check を省く API"] -. "境界を迂回" .-> D
```

elaborator、parser、REPL、tactic は入力を項にする教材部品です。正しさを決める入口は `Checker#check` と宣言検査です。`add_decl_without_checking` や信頼済み import はその検査を省くため、外部の証明の安全性を保証する用途には使えません。公式 Lean との照合例は [`ruby_tactics.md`](ruby_tactics.md) と [`tests.md`](tests.md) にあります。
