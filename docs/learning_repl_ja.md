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
- `forall (x : A), B`
- `A -> B` (右結合し、匿名 Π 型になる)
- 関数適用 `f x y` と括弧 `(f x)`
- 非負の自然数リテラル `0`, `42`
- `Type` は `Sort 1`、`Prop` は `Sort 0`
- コマンド `#check expression`, `#reduce expression`, `#whnf expression`

識別子は ASCII の英字または `_` で始まり、その後に英数字、`_`、`'`、`.` を続けられます。段落をまたぐ binder、Unicode 識別子、let、match、notation はありません。`#reduce` はこの教材が扱う項の範囲で、関数適用と binder の中も再帰して正規化します。`#whnf` は checker の weak-head normal form を表示し、ラムダ本体や未適用引数の中には入りません。どちらも kernel checker の還元規則を利用します。

Parser API:

```ruby
surface = MiniLean::LeanSyntaxParser.new.parse("fun (x : Nat) => x")
term, type = MiniLean::Elaborator.new(checker).elaborate(surface)
```

## 制約付き macro 拡張

macro は parser が認識する `@name(arg, ...)` 形式です。macro call は入力のトップレベル全体に限り、展開を再帰せず一度だけ行います。したがってこの API は binder 内へ展開を差し込まず、識別子をローカル変数へ捕獲させません。macro を登録する Ruby callback 自体は、呼び出し元が信頼する Ruby 拡張コードです。REPL は callback の出力が許可した surface AST の形か検証します。

```ruby
repl.register_macro("identity", arity: 1) do |type|
  [:lam, "x", type, [:name, "x"]]
end
# 入力: #check @identity(Nat)
```

Callback は surface AST を返します。`[:name, "x"]`, `[:nat, n]`, `[:sort, level]`, `[:app, ...]`, `[:lam, ...]`, `[:pi, ...]` のみが有効です。未知の macro、引数個数違い、不正 AST はエラーになります。一般の Ruby DSL や文字列評価はありません。

## 練習

1. `#check fun (A : Type) => fun (x : A) => x` の Π 型で、内側の body にある `var(1)` が何を指すか説明してください。
2. `#check forall (A : Type), A -> A` の `A -> A` を、binder 名付き Π と de Bruijn index で書き下してください。
3. `#check fun (x : Nat) x` を直して再実行してください。parser がどこで `=>` を要求したか確認します。
4. `identity` macro をもう一つの型引数で呼び、`#check @identity(Type)` が通るか観察してください。
5. `#reduce (fun (x : Nat) => x) 9` と `#whnf (fun (x : Nat) => x) 9` を比べてください。両方ともこの例では `9` ですが、未適用ラムダの本体にある式を変えると正規化範囲の違いが見えます。

補足: macro の展開は hygienic macro system ではありません。トップレベル限定という制約で binder capture の経路を閉じています。unification、型クラス探索、implicit 推論の適用順は教材用の簡略版で、Lean の elaborator 互換を目指していません。
