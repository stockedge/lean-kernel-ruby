# Ruby から学ぶ elaboration

この小さな elaborator は、名前付きの表面構文をカーネルが読む項に変換します。カーネルの表現は de Bruijn index を使うため、表面構文の `x` は束縛位置に応じた `var(0)` などに変わります。elaboration は `lib/elaboration.rb` に独立してあり、kernel checker の規則は変更しません。

## 触って動かす

```sh
ruby examples/elaboration.rb
```

プログラムでは `[:name, "a"]` が名前参照、`[:app, f, x]` が関数適用です。`[:lam, "x", domain, body]` は名前付きラムダ、`[:pi, "x", domain, codomain]` は依存関数型を表します。たとえば `[:lam, "x", [:name, "A"], [:name, "x"]]` は、束縛変数を `var(0)` に変えた恒等関数になります。

```ruby
checker = MiniLean::Checker.new
checker.declare("A", sort(0))
checker.declare("a", const("A"))
elaborator = MiniLean::Elaborator.new(checker)
term, type = elaborator.elaborate([:name, "a"])
```

返り値は `[kernel_term, inferred_type]` です。`expected:` を渡すと、その型に合うか unification で制約し、完了した項を checker に渡して最終確認します。

## 暗黙引数を推論する流れ

次の `identity` は最初の引数を `:implicit` にしています。2 番目の引数 `x` の型から、最初の型引数 `A` を推論できます。

```ruby
identity_type = pi(sort(0), pi(var(0), var(1)), info: :implicit)
identity_value = lam(sort(0), lam(var(0), var(0)), info: :implicit)
checker.declare("identity", identity_type, identity_value)
term, type = elaborator.elaborate([:app, [:name, "identity"], [:name, "a"]])
```

適用時に elaborator は Π 型を見て `?m0` を仮置きします。明示引数 `a` の型 `A` と Π の domain を unifier で合わせると `?m0 := A` が得られ、最終項は `identity A a` になります。代入前に occurs check が循環代入を拒み、範囲検査は現在の局所束縛から外へ出る de Bruijn 変数を拒みます。

## 依存 binder の中で unification する

Π 型や λ の binder 名は表示用です。unifier は domain を現在の文脈で比べ、body を binder が一つ増えた文脈で比べるため、次の二つは alpha-renaming されていても対応します。

```text
Π (A : Type), Π (x : A), A
Π (T : Type), Π (y : T), T
```

metavariable には作成時の局所スコープの大きさを記録します。たとえば外側の `A` の下で作った `?m` が内側の `x` の body で `A` に割り当てられると、保存時に `x` の束縛を除き、body へ戻すときに de Bruijn index を一段ずらします。外側で作った metavariable を内側の `x` 自体に割り当てると、スコープ外の変数を捕まえるため拒否します。

unifier は `const` の universe 引数のようなデータ配列を kernel 式タグ付き配列と分けてたどります。`[:succ, u]` のような level のタグは式の子ではなく、level 引数リストの各要素を順に比較します。これによりリストの先頭要素を式タグと取り違えません。

回帰例は `ruby -Itest test/elaboration_test.rb` で実行できます。ここで扱うのは構文に基づく最小 unification で、Lean の definitional equality や universe metavariable 推論を再現するものではありません。

## 境界と次の parser

これは教材用の最小実装です。パターンマッチング、overload、typeclass search、universe metavariables、postponed constraints、coercions、notation、エラーメッセージの候補表示はありません。unification は構文の一致を基本にしており、カーネルと同じ definitional equality 検索器ではありません。利用可能な checker reduction を使って Π 型を見る箇所はありますが、すべての制約を高度に正規化するものではありません。

将来 parser を接続するには、parser が上記の小さな surface AST を返す形が簡単です。名前は `[:name, "identifier"]`、関数適用は `[:app, fn, arg]` (複数引数なら後ろに続ける)、binder は `[:lam, name, domain, body]` または `[:pi, name, domain, codomain]` にします。その AST を `Elaborator.new(checker).elaborate(ast, expected: nil)` に渡してください。parser 側では de Bruijn index や metavariable ID を作らず、名前と構造だけを保持します。

テストは `ruby test/elaboration_test.rb` で実行できます。
