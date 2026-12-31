# parser と REPL を試す

[`learning_elaboration.md`](learning_elaboration.md) の surface AST を、短い名前付き構文から作る段階です。例とテストは次で実行できます。

```sh
ruby examples/learning_repl.rb
ruby test/learning_repl_test.rb
```

`examples/learning_repl.rb` は標準入力を読みます。起動したら次を入力してください。

```text
#check fun (x : Nat) => x
#reduce 12
#whnf (fun (x : Nat) => x) 9
#trace (fun (x : Nat) => x) 9
```

parser は `fun (x : A) => body`、`forall (x : A), body`、`A -> B`、関数適用、名前、自然数、`Type` / `Prop` を扱います。`#check` は parse → macro 展開 → elaboration → checker の順に処理します。

`#whnf` は checker の弱頭正規形 (`whnf`) を表示します。関数の頭部を簡約し、ラムダ本体や簡約に不要な引数の中までは進みません。`#reduce` は同じ checker の WHNF を使いながら、教材で扱う項の範囲で関数適用の関数・引数と Pi / lambda の domain・body にも再帰して正規化します。たとえば `#whnf (fun (x : Nat) => x) 9` は `9` になりますが、未適用ラムダの中に簡約可能な項を置くと `#reduce` はその本体まで処理し、`#whnf` はその位置に止まります。`#reduce` は Lean 全体の normalizer を実装したものではありません。

`#trace expression` は `#check` と同じ surface syntax と macro 展開、elaboration を通し、その項の型推論と `whnf` の実行を記録します。項・型・簡約結果・日本語の実行木を表示し、戻り値には再利用できる `{ term:, type:, whnf:, events: }` Hash も含めます。通常のコマンドは trace を有効にしません。

入力エラーは表示され、次の行へ進みます。構文とコマンドの詳しい範囲、macro の制限、練習問題は[日本語 REPL ガイド](learning_repl_ja.md)を参照してください。

surface AST を見たい場合は `MiniLean::LeanSyntaxParser.new.parse(source)` を呼びます。parser は項を検査せず、名前解決と kernel 項への変換は `MiniLean::Elaborator` が行います。暗黙引数などの制約を解いた後、elaborator は checker に最終項を渡します。

この構文は教材用の小さな部分集合です。コマンド宣言、型クラス探索、notation、coercion、複数行の binder block はありません。REPL が候補を表示したことだけでは、外部 Lean が受理した証明とは言えません。
