# 配列から証明検査まで

[目次に戻る](../README.md) ・ [テストの読み方](tests.md) ・ [次章　帰納型と商型](advanced.md)

## 1　型も値として渡す

Ruby の `->(x) { x }` に型を明記してみます。まず型 A を受け取り、次にその型の値 x を受け取る関数にします。

```lean
fun (A : Type) (x : A) => x
```

```ruby
identity = lam(sort(1), lam(var(0), var(0)))
```

左の枝は引数の型、右の枝は本体です。右の枝に進んだときだけ、その引数が使えるようになります。

```mermaid
flowchart TD
  L["lam　A を導入"] -->|引数の型| S["Sort 1 = Type"]
  L -->|本体　文脈は A| M["lam　x を導入"]
  M -->|引数の型| A["var 0 は A"]
  M -->|本体　文脈は x, A| X["var 0 は x"]
```

同じ `var(0)` が二度出ます。0 は「いま一番近い束縛」を指す距離です。これを de Bruijn インデックスと呼びます。変数名を x から y に変えても木は同じです。

| Lean の表記 | Ruby の組み立て方 | 意味 |
|---|---|---|
| Prop, Type | sort(0), sort(1) | 命題の宇宙、型の宇宙 |
| Nat | const("Nat") | 環境にある名前 |
| 7 | nat(7) | 自然数リテラル |
| ∀ x : A, B x | pi(a, b) | 結果の型が引数に依存できる関数型 |
| fun x : A => t | lam(a, t) | 関数そのもの |
| f x y | app(f, x, y) | app(app(f, x), y) の略 |
| let x : A := v; t | bind(a, v, t) | 局所定義 |

## 2　なぜ戻り値の型は var(1) か

[Checker#infer](../lib/checker.rb) の lam 分岐を二度通ります。文脈は先頭が最新です。

```mermaid
sequenceDiagram
  participant Outer as 外側の lam
  participant Inner as 内側の lam
  participant Lookup as 変数の検索
  Outer->>Inner: A を追加して本体の型を求める
  Inner->>Lookup: x を追加して var 0 の型を求める
  Lookup-->>Inner: 保存した A を一段ずらし var 1
  Inner-->>Outer: pi(var 0, var 1)
  Outer-->>Outer: pi(sort 1, pi(var 0, var 1))
```

x の型 A を保存した時点では文脈は A だけです。検索時には x が増えています。保存した 0 をそのまま返すと「x の型は x」と誤読します。そこで `shift(context[i], i + 1)` を使い、対象自身と後から増えた束縛の数だけずらします。

次に `app(identity, const("Nat"))` の型を求めます。`apply_type` は引数 Nat の型が Sort 1 であることを確かめ、結果の型に Nat を代入します。

```text
(A : Type) → (x : A) → A
       │ A := Nat
       ▼
             (x : Nat) → Nat
                    │ x := 7
                    ▼
                         Nat
```

この時点で 7 を計算結果として取り出す必要はありません。型を求める infer と、先頭を計算する whnf は別の仕事をします。

## 3　代入で変数を捕まえない

[Terms#substitute](../lib/terms.rb) が扱う例は `(fun x => fun y => x) z` です。外側に z があるとします。

```text
代入前の本体     λ y.  #1      文脈 [y, x, z]
                       ↑ x
渡す引数              #0      文脈 [z]
                       ↑ z
代入後           λ y.  #1      文脈 [y, z]
                       ↑ z
誤ってコピー     λ y.  #0      文脈 [y, z]
                       ↑ y に化ける
```

本体を歩いて通過した束縛の数を depth とします。この例では y のぶんだけ depth は 1 です。

| 条件 | 指すもの | 操作 |
|---|---|---|
| i < depth | 本体内で導入した変数 | そのまま |
| i = depth | 取り除く引数 | 渡された項の自由変数を depth だけずらす |
| i > depth | さらに外側の変数 | 距離を 1 減らす |

`map_vars` は木を歩く処理を共有します。lam と pi の引数型、let の型と値では depth を増やしません。手元で `test_capture_avoidance` の最後の式を見て、閉じた項が shift で変化しない理由を確認してください。

## 4　型の型と Prop

`universe(A)` は A の型を推論し、計算して Sort u が現れたら u を返します。7 の型は Nat なので、7 を関数の引数型として書くとここで拒否されます。

```mermaid
flowchart TD
  P["Π x : A, B x"] --> U["A : Sort u"]
  P --> V["x を仮定して B x : Sort v"]
  U --> Q{"v は 0 か"}
  V --> Q
  Q -->|はい| R["Sort 0　全体が命題"]
  Q -->|いいえ| T["Sort max(u, v)"]
```

これが具体的な自然数レベルに対する imax です。たとえば `∀ P : Prop, P` では Prop 自身は Sort 1 ですが、結論 P は Sort 0 に属します。全体は命題です。命題を作れることと、その証明を作れることは別です。

## 5　計算してから比べる

[Reduction#whnf](../lib/reduction.rb) は weak head normal form（弱頭正規形）まで進めます。先頭が λ なら、その下に未計算の式が残っていても止まります。

| 規則 | 入力 | 一段進めた結果 |
|---|---|---|
| δ | 登録済みの idNat | その定義の本体 |
| ζ | let x := 7; x | 7 |
| β | (fun x => x) 7 | 7 |
| ι | Nat.rec C z s 0 | z |

`test_nat_recursion` の double では、結果の型を決める関数 C に `fun _ : Nat => Nat` を使います。推論直後の型を Ruby の配列として比べると次の二つは異なります。

```text
推論された型    (i : Nat) → (fun _ : Nat => Nat) i
                                      │ β
期待する型      (i : Nat) →          Nat
```

`equal_terms?` は Π の中に入り、右辺どうしを比べる際に β 簡約します。したがって `check` は成功します。計算のほうでは初期値 0 に毎回 2 を加えます。

```text
double 3 → step 2 (double 2)
         → ((0 + 2) + 2) + 2
         → 6
```

## 6　証明を検査する

[Prelude](../lib/prelude.rb) に登録した Eq.refl の型は `(A : Sort u) → (x : A) → Eq A x x` です。A に Nat、x に 2 を渡すと、証明できるのは 2 = 2 です。

```mermaid
flowchart TD
  D["declare に型と証明項を渡す"] --> U{"型は Sort に属するか"}
  U -->|はい| I["証明項の型を推論　2 = 2"]
  I --> C{"宣言した命題と定義的に等しいか"}
  C -->|"2 = 1 + 1"| A["環境に登録"]
  C -->|"2 = 3"| E["Error　名前は残らない"]
  U -->|いいえ| E
```

さらに公式テストでは二つの等価性が登場します。

- **関数 η**。f と `fun x => f x` を比べるときは、新しい変数を導入して両方に同じ引数を与えます。外側の f を一段ずらす理由は第3節と同じです。
- **証明無関係性**。h₁ と h₂ の型が同じ命題 P なら、証明の中身が違っても等しく扱います。`Subtype.mk a h₁` と `Subtype.mk a h₂` を比べるときに効きます。P と Q という異なる命題そのものを同一視する規則ではありません。

### 手を動かす

`ruby test/checker_test.rb -n /false_equality/` で拒否例を実行します。次にテストの目標の 3 を `app(const("Nat.add"), nat(1), nat(1))` に変え、`rejects` を外します。今度は登録できるはずです。理由を第5節の規則と結び付けて説明できれば、検査の流れを一通り追えています。
