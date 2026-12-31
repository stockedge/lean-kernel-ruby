# 小さな実験の進め方

教材の例を一つ変更して、Ruby checker の判断と実際の項を確かめます。最初に[学習ロードマップ](learning_path.md)を順に進めてください。

1. `examples/` の一つを選び、型や引数を一箇所だけ変える。
2. 例を実行して `term`、`type`、またはエラーを読む。
3. 対応する `test/` を実行し、変更した境界に回帰がないか確認する。
4. tactic や elaboration が返した項は `checker.check(term, expected)` でも確かめる。
5. trace を有効にして、`infer` と `whnf` の実呼び出し、簡約段階を追う。

```sh
ruby examples/learning_trace.rb
ruby -Itest test/learning_trace_test.rb
ruby examples/elaboration.rb
ruby test/elaboration_test.rb
```

## 問いの例

- `examples/learning_trace.rb` の `Nat.add` を別の引数にすると、どの `:step` イベントで結果が変わるか。
- `examples/elaboration.rb` の `identity` から暗黙指定を外すと、どの引数が項に明示されるか。
- `examples/ruby_tactics.rb` の候補項を `sort(0)` に置き換えると、最終検査はどの例外を出すか。
- `examples/learning_repl.rb` へ壊れた行を入れた後、次の有効な行が処理されるか。

実験は小さく保ち、失敗した項とエラーを一緒に記録すると、入力段階の問題と checker の規則を分けて読めます。tactic、macro、parser は任意の Ruby 実装なので、それらの出力を信頼の根拠にはしません。完成した項を Checker が受理することがこの教材内の検査境界です。`add_decl_without_checking` と信頼済み import はこの境界を迂回します。
