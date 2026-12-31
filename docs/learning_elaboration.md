# Ruby から学ぶ elaboration

この小さな elaborator は、名前付きの表面構文をカーネルが読む項に変換します。カーネルの表現は de Bruijn index を使うため、表面構文の `x` は束縛位置に応じた `var(0)` などに変わります。elaboration は `lib/elaboration.rb` に独立してあり、kernel checker の規則は変更しません。

## 触って動かす

```sh
ruby examples/elaboration.rb
```

プログラムでは `[:name, "a"]` が名前参照、`[:app, f, x]` が関数適用、`[:hole]` が明示的な `_` placeholder です。`[:lam, "x", domain, body]` は名前付きラムダ、`[:pi, "x", domain, codomain]` は依存関数型を表します。たとえば `[:lam, "x", [:name, "A"], [:name, "x"]]` は、束縛変数を `var(0)` に変えた恒等関数になります。

```ruby
checker = MiniLean::Checker.new
checker.declare("A", sort(0))
checker.declare("a", const("A"))
elaborator = MiniLean::Elaborator.new(checker)
term, type = elaborator.elaborate([:name, "a"])
```

返り値は `[kernel_term, inferred_type]` です。`expected:` を渡すと、その型に合うか unification で制約し、完了した項を checker に渡して最終確認します。

## 型注釈つき let と型推論つき let

表面 AST は `[:let, name, type_or_nil, value, body]` です。型注釈と値は let の外側の文脈で調べます。本文だけが `name` を見られ、同じ名前がすでにある場合は最も内側の束縛が選ばれます。

```ruby
surface = [:let, "T", [:sort, 0], [:name, "A"],
           [:lam, "x", [:name, "T"], [:name, "x"]]]
term, type = elaborator.elaborate(surface)
```

```mermaid
flowchart LR
  A[外側文脈で注釈と値を検査] --> B{型注釈あり?}
  B -->|あり| C[値の型を注釈と照合]
  B -->|nil| D[値から型を推論]
  C --> E[本文に名前と型と値を追加]
  D --> E
  E --> F[本文を名前付きで elaboration]
  F --> G[本文の型から値を代入]
  G --> H[kernel let と完成した型]
```

上の例では本文の型が let 束縛 `T` を参照するため、`T := A` をその型へ代入します。結果の kernel term は `let T : Sort 0 := A; fun (x : T) => x`、返る型は `Π (x : A), A` です。型注釈のない `[:let, "x", nil, value, body]` は値の型を使います。`nil` は推論依頼で、未解決 metavariable を作る穴ではありません。未知名、型でない注釈、注釈と合わない値は拒否されます。

シャドーイングも通常の束縛と同じです。本文の `[:name, "x"]` は最近追加された `x` を参照し、kernel 表現では `var(0)` になります。外側の `x` は `var(1)` です。let の値は新しい束縛の外で検査するので、値から同じ let の名前を参照することはできません。elaborator は本文を調べる間、型だけでなく let の値も局所文脈に保ちます。このため checker は局所名 `A` を定義値 `Nat` まで簡約できます。

```ruby
surface = [:let, "A", [:sort, 1], [:name, "Nat"],
           [:let, "x", [:name, "A"], [:nat, 3], [:name, "x"]]]
term, type = elaborator.elaborate(surface)
```

外側の let が作る文脈には `A : Sort 1 := Nat` が残ります。内側の注釈 `A` は局所変数 `var(0)` として表し、値 `3 : Nat` との照合時に checker がその定義値へ還元します。内側の `x` の型も let 値 `3` を代入して外側へ戻すため、完成した式の型は `Nat` です。この手順はラムダ binder の下でも同じです。

## 暗黙引数を推論する流れ

次の `identity` は最初の引数を `:implicit` にしています。2 番目の引数 `x` の型から、最初の型引数 `A` を推論できます。

```ruby
identity_type = pi(sort(0), pi(var(0), var(1)), info: :implicit)
identity_value = lam(sort(0), lam(var(0), var(0)), info: :implicit)
checker.declare("identity", identity_type, identity_value)
term, type = elaborator.elaborate([:app, [:name, "identity"], [:name, "a"]])
```

適用時に elaborator は Π 型を見て `?m0` を仮置きします。明示引数 `a` の型 `A` と Π の domain を unifier で合わせると `?m0 := A` が得られ、最終項は `identity A a` になります。代入前に occurs check が循環代入を拒み、範囲検査は現在の局所束縛から外へ出る de Bruijn 変数を拒みます。

## 明示的 `_` placeholder

式の中の `_` は parser が `[:hole]` に変えます。hole は項自身とその型の二つの metavariable を作り、適用の Π domain が型を、後続の依存引数が項を制約します。

```lean
(fun (A : Type) (x : A) => x) _ 3
```

`3` の型が `Nat` なので、unifier は先行する `_` を `Nat` に決めます。elaborator の出力は `((fun (A : Type) (x : A) => x) Nat) 3 : Nat` です。hole は binder の中でも現在の局所文脈に結び付きます。

```lean
fun (A : Type) (x : A) => (fun (B : Type) (y : B) => y) _ x
```

この `_` は後ろの `x` の型から `A` に解決されます。hole より後に項を制約する引数がなければ、たとえば `(fun (x : Nat) => x) _` は未解決 metavariable として拒否されます。unifier は作成時より後の binder を捕捉する代入も拒みます。`_` を binder 名に書いたときは binder slot の文字列 `"_"` で、式中の `[:hole]` と別です。bare `_` を式位置に置く parser syntax は常に placeholder を意味します。

## 依存 binder の中で unification する

Π 型や λ の binder 名は表示用です。unifier は domain を現在の文脈で比べ、body を binder が一つ増えた文脈で比べるため、次の二つは alpha-renaming されていても対応します。

```text
Π (A : Type), Π (x : A), A
Π (T : Type), Π (y : T), T
```

metavariable には作成時の局所スコープの大きさを記録します。たとえば外側の `A` の下で作った `?m` が内側の `x` の body で `A` に割り当てられると、保存時に `x` の束縛を除き、body へ戻すときに de Bruijn index を一段ずらします。外側で作った metavariable を内側の `x` 自体に割り当てると、スコープ外の変数を捕まえるため拒否します。

暗黙引数の穴は binder や let の中でも同じ規則です。穴の代入に別の穴が入ったときは、後から解決した代入まで追って具体化するため、`?m0 := ?m1`, `?m1 := A` は繰り返し具体化しても `A` になります。occurs check は Π や λ の body の奥まで調べ、`?m := Π (x : A), ?m` のような循環を拒みます。この surface AST には明示的 `_` hole はなく、let の `type_or_nil == nil` はその値の型を推論する指定です。

unifier は `const` の universe 引数のようなデータ配列を kernel 式タグ付き配列と分けてたどります。`[:succ, u]` のような level のタグは式の子ではなく、level 引数リストの各要素を順に比較します。これによりリストの先頭要素を式タグと取り違えません。

回帰例は `ruby -Itest test/elaboration_test.rb` で実行できます。ここで扱うのは構文に基づく最小 unification で、Lean の definitional equality や universe metavariable 推論を再現するものではありません。

## 境界と次の parser

これは教材用の最小実装です。パターンマッチング、overload、typeclass search、universe metavariables、postponed constraints、coercions、notation、エラーメッセージの候補表示はありません。unification は構文の一致を基本にしており、カーネルと同じ definitional equality 検索器ではありません。利用可能な checker reduction を使って Π 型を見る箇所はありますが、すべての制約を高度に正規化するものではありません。

将来 parser を接続するには、parser が上記の小さな surface AST を返す形が簡単です。名前は `[:name, "identifier"]`、関数適用は `[:app, fn, arg]` (複数引数なら後ろに続ける)、binder は `[:lam, name, domain, body]` または `[:pi, name, domain, codomain]` にします。その AST を `Elaborator.new(checker).elaborate(ast, expected: nil)` に渡してください。parser 側では de Bruijn index や metavariable ID を作らず、名前と構造だけを保持します。

テストは `ruby test/elaboration_test.rb` で実行できます。
