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

parser は `fun (x : A) => body`、複数 binder、`forall` / `∀`、`A -> B` / `A → B`、関数適用、名前、自然数、`Type` / `Prop` を扱います。lambda の矢印は `=>`、`⇒`、`↦` を使えます。`#check` は parse → macro 展開 → elaboration → checker の順に処理します。

`#whnf` は checker の弱頭正規形 (`whnf`) を表示します。関数の頭部を簡約し、ラムダ本体や簡約に不要な引数の中までは進みません。`#reduce` は同じ checker の WHNF を使いながら、教材で扱う項の範囲で関数適用の関数・引数と Pi / lambda の domain・body にも再帰して正規化します。たとえば `#whnf (fun (x : Nat) => x) 9` は `9` になりますが、未適用ラムダの中に簡約可能な項を置くと `#reduce` はその本体まで処理し、`#whnf` はその位置に止まります。`#reduce` は Lean 全体の normalizer を実装したものではありません。

`#trace expression` は `#check` と同じ surface syntax と macro 展開、elaboration を通し、その項の型推論と `whnf` の実行を記録します。項・型・簡約結果・日本語の実行木を表示し、戻り値には再利用できる `{ term:, type:, whnf:, events: }` Hash も含めます。通常のコマンドは trace を有効にしません。

入力エラーは表示され、次の行へ進みます。構文とコマンドの詳しい範囲、macro の制限、練習問題は[日本語 REPL ガイド](learning_repl_ja.md)を参照してください。

surface AST を見たい場合は `MiniLean::LeanSyntaxParser.new.parse(source)` を呼びます。parser は項を検査せず、名前解決と kernel 項への変換は `MiniLean::Elaborator` が行います。暗黙引数などの制約を解いた後、elaborator は checker に最終項を渡します。

複数 binder は単一 binder AST の入れ子になります。`fun (A : Type) (x : A) => x` は `[:lam, "A", [:sort, 1], [:lam, "x", [:name, "A"], [:name, "x"]]]` です。`let x := value; body` と `let x : A := value; body` は `[:let, name, type_or_nil, value, body]` になり、型注釈なしは `nil` です。

登録 macro の callback もこの let AST を返せます。返却 AST は surface AST の許可リストで再帰検査され、let の値・注釈・body の各子式も有効な形でなければなりません。

```mermaid
flowchart TD
  A["外側の束縛 A"] --> B["内側の束縛 x : A"]
  B --> C["let y : A := x"]
  C --> D["body から y, x, A が見える"]
  C --> E["値 x は y を追加する前に検査"]
```

例: `let x := 4; let x : Nat := x; x` では内側の let の値は外側の `x` を指し、最後の `x` は内側の束縛を指します。let の注釈と値は現在の文脈で検査し、let の body だけに新しい名前を追加します。

この構文は教材用の小さな部分集合です。コマンド宣言、型クラス探索、notation、coercion、Unicode binder 名、match はありません。REPL が候補を表示したことだけでは、外部 Lean が受理した証明とは言えません。

## 練習

1. `fun (A : Type) (x : A) => x` を二つの単一 binder に展開し、`x` の body が `var(0)`、型 `A` が `var(1)` になる理由を書いてください。
2. `∀ (A : Type) (x : A), A` を nested Pi AST に書き換えてください。`forall` と Unicode `∀` の parse 結果も比べます。
3. `let x := 4; let x : Nat := x; x` の外側・内側それぞれの参照先を図の文脈に書き込みます。次に `#trace` で生成された項と型を確認してください。
4. `fun (A : Type) (x : A) ⇒ x` を `#verify` し、公式 Lean の結果と Ruby checker の `#check` を比べます。
