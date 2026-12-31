# 小さな Lean 風構文を読む REPL

この教材用 REPL は、Ruby で書いた再帰下降 parser、surface AST、elaborator、kernel checker を順番につなぎます。`eval` は使いません。入力文字列を Ruby コードとして実行する処理もありません。

```mermaid
flowchart LR
  A[入力行] --> B{#check / #reduce}
  B --> C[LeanSyntaxParser]
  C --> D{行全体が @macro(...) ?}
  D -->|はい| E[登録済み macro を一度だけ展開]
  D -->|いいえ| F[Surface AST]
  E --> F
  F --> G[Elaborator: 名前、implicit、型を解決]
  G --> H[Checker: 完成した項を検査]
  H --> I{コマンド}
  I -->|#check| J[項と型を表示]
  I -->|#reduce| K[サポート項を再帰的に正規化]
  I -->|#whnf| L[弱頭正規形を表示]
  I -->|#verify| M[term と type を JSON 化]
  M --> N[タグを Expr に復元し scope を検査]
  N --> O[公式 Lean 4.37.1 が kernel check]
  O --> P[受理 / 拒否 / Lean 不在]
```

## 動かす

対話型:

```sh
ruby examples/learning_repl.rb
```

同じ入力を再現できる transcript:

```sh
Get-Content examples/elaboration_transcript.in -Raw | ruby examples/learning_repl.rb
```

この入力と記録済み出力は [`examples/elaboration_transcript.in`](../examples/elaboration_transcript.in) と [`examples/elaboration_transcript.out`](../examples/elaboration_transcript.out) にあります。壊れた `fun` 行のエラー後も次の行が評価される様子も含みます。

## 受け付ける構文

- `fun (x : A) => body`
- `fun (x : A) (y : B) => body` (複数 binder; 後の domain から前の binder を参照できます)
- `forall (x : A), B`
- `A -> B`、`A → B` (右結合し、匿名 Π 型になる)
- `let x : A := value; body` と型注釈を省いた `let x := value; body`
- 関数適用 `f x y` と括弧 `(f x)`
- 非負の自然数リテラル `0`, `42`
- expression position の `_` placeholder
- `Type` は `Sort 1`、`Prop` は `Sort 0`
- `forall` / `∀`、`=>` / `⇒` / `↦` も対応する binder 記号として使えます
- コマンド `#check expression`, `#reduce expression`, `#whnf expression`, `#verify expression`

識別子は ASCII の英字または `_` で始まり、その後に英数字、`_`、`'`、`.` を続けられます。Unicode の論理記号は一部対応していますが、Unicode 識別子、`match`、一般の notation はありません。`#reduce` はこの教材が扱う項の範囲で、関数適用と binder の中も再帰して正規化します。`#whnf` は checker の weak-head normal form を表示し、ラムダ本体や未適用引数の中には入りません。どちらも kernel checker の還元規則を利用します。

`_` は式の中では `[:hole]` になり、型と値の制約が最後まで解決した場合だけ完成項になります。関数の結果型に続く依存引数から項が決まるケースと binder 内で外側の名前へ解決するケースをサポートします。項を決める制約がない `_` は未解決 metavariable としてエラーです。binder slot の `"_"` は表示名として保持され、式位置の placeholder とは別です。通常の parser source では bare `_` は常に placeholder なので、`_` という名前の binder を式中から参照する構文はありません。

Parser API:

```ruby
surface = MiniLean::LeanSyntaxParser.new.parse("fun (x : Nat) => x")
term, type = MiniLean::Elaborator.new(checker).elaborate(surface)
```

## 公式 Lean による任意検証

`#verify` は明示的に入力した行だけを外部 Lean で確かめます。通常の `#check` / `#reduce` は Ruby カーネル内で完結します。`#verify` は elaborator の返した term と inferred type を Ruby の JSON serializer で一時ファイルへ保存し、固定の `tools/verify_elaboration.lean` にファイル名を argv で渡します。ユーザーの入力を Lean ソースへ埋め込まず、shell command 文字列も組み立てません。Lean 側は JSON の許可済みタグを `Expr` に復元し、公式 `Kernel.check` と型の definitional equality を呼びます。Ruby 側の判定を信頼せず、公式 kernel の結果を別に表示します。

```text
#verify fun (A : Type) => fun (x : A) => x
official Lean verification: accepted (...)
#verify 5
official Lean verification: accepted (...)
#verify let A := Nat; let x : A := 3; x
official Lean verification: accepted (...)
```

Ruby API は `MiniLean::OfficialLeanVerifier.new.verify(term: term, type: type)` です。`Lean 4.37.1` が PATH にない、または別バージョンなら `:unavailable` を返して REPL を継続します。`lean_command:` で実行ファイル名を指定できます。

Bridge はタグごとに配列の長さと値の型を厳密に調べます。`sort` / `nat` / `var` は2要素、`const` / `app` は3要素、`lam` / `pi` は3要素か binder name と info を加えた5要素、`let` は型・値・本体・名前・`nondep` の6要素です。短い Ruby let tuple は bridge が名前と `false` を補って正規形へ変換します。末尾に無視される値を付けたり、自然数の場所へ文字列を渡したりした term は、Lean を起動する前に `:rejected` になります。Lean 側も arity を再検証し、渡された型の推論結果が Sort であることを確認してから、項の inferred type と比較します。

Binder scope は両側で検査します。`var(0)` は直近の binder、`var(1)` はその一つ外側を指します。Π / λ / let の本体に入るときだけ有効な深さが一つ増え、ドメイン・let の値は外側の深さのままです。範囲外の index は Lean へ送る前に拒否します。入れ子 let では、各値をその let より外側の scope で検査し、本体だけで新しい名前を有効にします。

```text
let A : Type := Nat;       -- A の値 Nat は外側の scope
  let x : A := 3;          -- x の型 A は A の scope
    x                      -- 本体では x が var(0)、A が var(1)

Π / λ / let の binder
├─ domain, let value : 現在の深さ
└─ body               : 深さ + 1
   └─ var(i) は i < 深さ のときだけ有効
```

名前は表示文字列へ平坦化せず、`{"components": [["str", "Nat"], ["num", 2]]}` のようなタグ付き成分列で渡します。`StructuredName` はその成分列をそのまま保ちます。String 名は canonical wire 表記なら成分として読むため、`"a.b"` は2つの文字列成分、`"2"` は数値成分、`"«2»"` は数字文字列の成分になります。`"_"` は文字列の `_` 成分で、匿名名の空成分列とは別です。`"a..b"` のような非canonical表示は一つの文字列成分として保持します。リテラルの `[anonymous]` 成分には `StructuredName.str(StructuredName.anonymous, "[anonymous]")` を使います。

`verify_many` は各入力位置を ID で関連付け、形式不正な行を個別に拒否した後も、ほかの有効な行を一度の Lean 起動で検査します。Lean 実行ファイルがない場合は、有効な各行に `:unavailable` を返します。macro の検証はトップレベル展開済み AST を確かめるため、callback 実行そのものを Lean に委ねるわけではありません。Lean がない環境でも parser/elaborator の教材機能はそのまま使えます。

## 制約付き macro 拡張

macro は parser が認識する `@name(arg, ...)` 形式です。macro call は入力のトップレベル全体に限り、展開を再帰せず一度だけ行います。したがってこの API は binder 内へ展開を差し込まず、識別子をローカル変数へ捕獲させません。macro を登録する Ruby callback 自体は、呼び出し元が信頼する Ruby 拡張コードです。REPL は callback の出力が許可した surface AST の形か検証します。

```ruby
repl.register_macro("identity", arity: 1) do |type|
  [:lam, "x", type, [:name, "x"]]
end
# 入力: #check @identity(Nat)
```

Callback は surface AST を返します。`[:name, "x"]`, `[:nat, n]`, `[:sort, level]`, `[:app, ...]`, `[:lam, ...]`, `[:pi, ...]`, `[:let, name, type_or_nil, value, body]` が有効です。未知の macro、引数個数違い、不正 AST はエラーになります。一般の Ruby DSL や文字列評価はありません。

## 練習

1. `#check fun (A : Type) => fun (x : A) => x` の Π 型で、内側の body にある `var(1)` が何を指すか説明してください。
2. `#check forall (A : Type), A -> A` の `A -> A` を、binder 名付き Π と de Bruijn index で書き下してください。
3. `#check fun (x : Nat) x` を直して再実行してください。parser がどこで `=>` を要求したか確認します。
4. `identity` macro をもう一つの型引数で呼び、`#check @identity(Type)` が通るか観察してください。
5. `#reduce (fun (x : Nat) => x) 9` と `#whnf (fun (x : Nat) => x) 9` を比べてください。両方ともこの例では `9` ですが、未適用ラムダの本体にある式を変えると正規化範囲の違いが見えます。

補足: macro の展開は hygienic macro system ではありません。トップレベル限定という制約で binder capture の経路を閉じています。unification、型クラス探索、implicit 推論の適用順は教材用の簡略版で、Lean の elaborator 互換を目指していません。`#verify` が公式カーネルに通っても、Ruby の elaboration が Lean の elaborator と同等という意味にはなりません。
