# 帰納型と商型を Ruby で追う

## 構造体の値をいつ同一視できるか

型が値に依存する例で、カーネルの等価性判定を観察しよう。
`P : EtaBox → Type` は値を受け取って型を返す関数だ。
`v : P x` を用意して `def w : P y := v` を登録すると、
カーネルは `P x` と `P y` を比較する。ここで P は定義を持たないので、
引数 x と y が定義的に等しいかどうかが問題になる。

次の図では EtaBox は再帰せず、添字がなく、構成子は一つとする。
実験では相互宣言の途中で意図的にエラーを起こし、例外が保存した環境を使う。

```mermaid
flowchart TD
  A["P x と P y を比較"] --> B{"EtaBox.mk の登録状況"}
  B -->|名前だけ判明| C["構成子の検索で unknownConstant"]
  B -->|フィールドが 0 個| D["同じ型の x と y は等しい"]
  B -->|Nat のフィールドが 1 個| E{"y はどんな値か"}
  E -->|別の公理| F["等しいとは判定できず型不一致"]
  E -->|x の射影から再構築| G["x と EtaBox.mk x.1 は η 規則で等しい"]
```

[型の登録処理](../lib/inductive.rb) ではフィールド数の欄を最初は
`nil` にする。構成子の登録時に初めて具体的な数が入る。
[等価性判定](../lib/reduction.rb) の `unit_like_types` で
`nil` と `0` を区別する理由は、構成子を検索できない段階で
「どの値も同じ」と結論してしまうのを防ぐためだ。

`ruby tools/nested_names_probe.rb` の `NESTNAME eta` で始まる4行が
この図の各結果に対応する。[Ruby 版](../tools/nested_names_probe.rb) と
[Lean 版](../tools/NestedNames.lean) で同じ順序で宣言を登録している。

## 構成子の名前と型はいつ分かるか

たとえば `SnapBox α` に構成子が一つあり、その引数が
`List (SnapBox α)` だとする。型の登録時に構成子の名前は分かる。
その時点では構成子の型をまだ検査しているので、名前で検索しても型は取れない。
この違いは失敗時の環境を次の宣言の入力にすると観察できる。

```mermaid
flowchart TD
  A["SnapBox を登録し、構成子名 SnapBox.node を記録"] --> B{"構成子の型を検査"}
  B -->|戻り値の型が未知| C["早い段階の例外環境"]
  B -->|成功| D["SnapBox.node の型を登録"]
  D --> E["補助再帰子 SnapBox.rec_1 の名前が衝突"]
  E --> F["遅い段階の例外環境"]
  C --> G["射影すると SnapBox.node が見つからない"]
  F --> H["射影の型は List (SnapBox Nat)"]
```

Ruby では [register_family_headers](../lib/inductive.rb) が射影に必要な
パラメータ数、構成子名、添字の数を配列に保存する。
[射影の型推論](../lib/recursor.rb) は構成子名から型を検索し、
共通パラメータに `Nat` を代入してフィールドの型を求める。
構成子自身の検査中にこの射影を使っても、未登録の構成子を先取りできない。

同じ二つの環境に、子を `SnapBox NextTree` に入れる帰納型
`NextTree` を追加してみよう。早い段階では構成子の検索で止まる。
遅い段階では SnapBox と List の両方を展開でき、補助型が二つできる。
どちらの実験も元の環境には宣言を残さない。
[Ruby の実験](../tools/nested_names_probe.rb) と
[Lean の実験](../tools/NestedNames.lean) は
`ruby tools/nested_names_probe.rb` で照合できる。

## 入れ子の帰納型で名前の重複が起きる場所

`NameTree` の子を `BagTest NameTree` に入れると、検査中だけ
`BagTest NameTree` に対応する補助型が必要になる。
ここではマクロが作った BagTest にスコープ番号 42 が付いている。
補助型の連番 1 とスコープ番号 42 は別々に扱う。

```mermaid
flowchart TD
  A["BagTest._@.Demo._hyg.42"] --> B["基底名に _nested を前置し、連番 _1 を付ける"]
  B --> C["_nested.BagTest_1._@.Demo._hyg.42"]
  C --> D["コンストラクタの親を補助型に置き換える"]
  D --> E["_nested.BagTest_1.«_@».Demo._hyg.42.mk"]
  E --> F{"同名の宣言があるか"}
  F -->|ある| G["alreadyDeclared で拒否"]
  F -->|ない| H["コンストラクタの検査を続ける"]
```

[Names.append_after](../lib/names.rb) は基底名に接尾辞を付ける。
帰納法の仮定名を作るときも同じ処理で `_ih` を付ける。
一方、末尾に `mk` という成分が続くと、名前全体の末尾はスコープ番号では
なくなる。エクスポート時には途中の `_@` が `«_@»` と表記される。

`ruby tools/nested_names_probe.rb` を実行し、`NESTNAME scoped` の3行を
読むと、正常な宣言、正値性違反、名前の重複で検査結果を比較できる。

## 型 P は命題か

たとえば `P : Sort (imax (max u v) 0)` とする。右端の 0 だけで
`imax (max u v) 0 = 0` と分かる。つまり `P : Prop` だ。
左側の `max u v` を計算する必要はない。

```mermaid
flowchart TD
  P["proposition?(P, ctx)"] --> S["known_sort で Sort のレベルを取り出す"]
  S --> Z{"Levels.zero? が見る節点"}
  Z -->|0| Y["命題"]
  Z -->|succ または変数| N["常に命題とは言えない"]
  Z -->|imax| R["右だけを調べる"]
  R --> Z
  Z -->|max| B["左右がともにゼロか調べる"]
```

`p : P` と `q : P` があるとき、P が命題なら、証明の中身が違っても
カーネルは p と q を等しいとみなす。これが proof irrelevance だ。
一方、`imax 0 u` は u が 1 なら 1 になる。任意の u について
この規則で p と q を同一視することはできない。

[定理の登録](../lib/environment.rb)、[証明の比較](../lib/reduction.rb)、
[射影の検査](../lib/recursor.rb) はこの判定を共有する。

[入門編](guide.md) ｜ [実装と検査の対応表](coverage.md) ｜ [再現手順](tests.md)

入門編では、関数の型が分かっている状態から始めた。ここでは型そのものを新しく定義する。次のコマンドで、この章に出てくる計算だけを試せる。

```sh
ruby test/all.rb -n "/polymorphic_list|indexed_recursion|nested_list|quotient/"
```

## 1　リストの宣言に何が含まれるか

次の型は、どの要素型 A に対しても、空のリストと先頭に一つ要素を足したリストを作れると宣言する。

```lean
inductive L (A : Type) where
  | nil : L A
  | cons : A → L A → L A
```

下はリポジトリ直下の irb に貼り付けられる例。標準の List とは別に L を登録する。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms
k = MiniLean::Prelude.new
list = const("L")
empty = forall(sort(1)) { |a| app(list, a) }
cons = forall(sort(1)) { |a| pi(a, pi(app(list, a), app(list, a))) }
ctors = { "nil" => empty, "cons" => cons }
k.inductive({ "L" => [pi(sort(1), sort(1)), ctors] }, parameters: 1)
```

`forall` は引数を一意な札で表し、ブロックを閉じるときに札を変数番号に戻す。[binders.rb](../lib/binders.rb) の telescope は逆向きに Π を開く。札を使うと、内側で引数が増えても A が何番かを手で数えずに済む。

```mermaid
flowchart TD
  A["inductive を呼ぶ"] --> B["型の末尾が Sort か確認"]
  B --> C["型名を仮登録"]
  C --> D["各コンストラクタの型を検査"]
  D --> E["戻り先・共通パラメータ・宇宙・正値性を確認"]
  E --> F["再帰子の型を組み立てて検査"]
  F --> H["構成子ごとに簡約前後の型を比較"]
  H --> I["入れ子があれば復元した宣言も検査"]
  I --> G["型・コンストラクタ・再帰子が利用可能"]
  D -->|失敗| R["登録前の環境を復元"]
  E -->|失敗| R
  F -->|失敗| R
  H -->|失敗| R
  I -->|失敗| R
```

型名を先に登録するのは cons の引数に L が出てくるからだ。途中で失敗したとき L だけが残ると、以後の検査で未完成の宣言を使えてしまう。[test_positivity_and_rollback](../test/extended_test.rb) は拒否後に両方の名前が消えたことも確かめる。

## 2　再帰子を組み立てる

再帰子とは、値の作り方ごとに処理を一つ渡して結果を得る関数だ。どんな型の結果が欲しいかを表す関数を motive と呼ぶ。リストの長さなら、どのリストに対しても結果の型は Nat になる。

```text
L.rec の引数                         長さを求める場合
A  : Type                            Nat
C  : L A → Sort v                    fun _ => Nat
z  : C nil                           0
s  : (x : A) → (xs : L A) →
     C xs → C (cons x xs)            fun x xs ih => ih + 1
ys : L A                             [4, 9]
────────────────────────────────────────────────────
結果 : C ys                          2
```

[branch_type](../lib/recursor.rb) はコンストラクタの元の引数 x と xs の後ろに、再帰的な引数 xs に対する結果 ih を追加する。この ih が証明では帰納法の仮定になる。実行時には [reduce_recursor](../lib/recursor.rb) が同じ順番で引数を組み立て直す。

```mermaid
sequenceDiagram
  participant A as 長さ 4と9のリスト
  participant B as 長さ 9のリスト
  participant C as 長さ 空リスト
  A->>B: cons の末尾を再帰処理
  B->>C: cons の末尾を再帰処理
  C-->>B: nil の分岐で 0
  B-->>A: ih に 1 を足して 1
  A-->>A: ih に 1 を足して 2
```

先ほどの irb の続きで計算できる。

```ruby
n = const("Nat")
t = app(list, n)
xs = app(const("nil"), n)
[9, 4].each { |x| xs = app(const("cons"), n, nat(x), xs) }
step = lam(n, lam(t, lam(n, app(const("Nat.add"), var(0), nat(1)))))
term = app(const("L.rec", 1), n, lam(t, n), nat(0), step, xs)
k.check(term, n) # true
k.whnf(term)     # ["nat", 2]
```

## 3　パラメータと添字を分ける

`Vec A n` で A は再帰の途中も同じだが、長さ n は変わる。前者をパラメータ、後者を添字と呼ぶ。実装では共通の先頭引数の個数を parameters で指定する。

```text
同じ A を保つ                      添字は 1 ずつ増える
Vec A 0  ── cons a ──▶ Vec A 1  ── cons b ──▶ Vec A 2
   ▲                     ▲                     │
   └──── 再帰で戻る ─────┴──── 再帰で戻る ─────┘
```

[添字付き再帰のテスト](../test/boundary_test.rb) は要素を省いた V で、値が V 2 なのに添字 1 を渡すと拒否されることも確認する。再帰呼び出しでは、対象のコンストラクタ型に実引数を代入し、子の型から添字を取得する。

## 4　どこに再帰が現れてよいか

[analyze_branch](../lib/inductive.rb) が調べる対象は、コンストラクタの各フィールドの型である。

| フィールド型 | 結果 | 理由 |
|---|---|---|
| Tree | 受理 | 子を直接取り出せる |
| Nat → Tree | 受理 | 番号を与えると子を取り出せる |
| Tree → Nat | 拒否 | フィールドが Tree を入力に要求する |
| (Tree → Nat) → Nat | 拒否 | 外側の引数型に Tree が含まれる |

これが厳密な正値性の検査で扱う基本形だ。Nat → Tree のとき、帰納法の仮定も関数になり、番号 i を与えると子 i の計算結果を返す。引数を閉じる前に外側の自由変数をずらす処理は close_open にある。

### 相互再帰と入れ子

```mermaid
flowchart LR
  subgraph M["相互再帰"]
    E["Even"] -->|es の引数| O["Odd"]
    O -->|os の引数| E
  end
  subgraph N["入れ子の展開"]
    T["Tree"] -->|node の子たち| L["List Tree"]
    L -->|cons の先頭| T
    L -->|cons の末尾| L
  end
```

左では二つの型に対する motive を先に並べ、全分岐を共有する。右では [nested.rb](../lib/nested.rb) が登録済みの容器型を Tree 用に具体化する。葉を数える場合、leaf は 1、node は子の合計、nil は 0、cons は先頭と末尾の和になる。[実行例](../test/nested_test.rb) では二枚の葉を数える。補助再帰子の名前は Tree.rec_1 になる。

親型が Rose A のようにパラメータを取るときは、A を札に置き換えてから容器を探す。List (List Tree) のように重なる場合は、外側のリスト、内側のリストの順に motive を生成する。両方のコンストラクタ名が同じなので、分岐表は型ごとに分けてある。

## 5　Prop とデータの境界

同じ命題の証明は定義的に等しく扱える。もし自然数を隠した存在証明から自由に数を取り出せると、異なる自然数を隠した二つの証明を区別できてしまう。

```mermaid
flowchart TD
  P{"帰納型は常に Type 以上か"} -->|はい| A["データへの除去を許す"]
  P -->|いいえ| Z{"コンストラクタ数"}
  Z -->|ゼロ| A
  Z -->|複数| R["結果を Prop に制限"]
  Z -->|一つ| F{"全フィールドが証明か添字から得られるか"}
  F -->|はい| A
  F -->|いいえ| R
```

制約は再帰子の motive の宇宙に反映する。直接の射影にも独立した検査がある。等式 Eq は特別な例になる。唯一のコンストラクタ refl がパラメータ以外のフィールドを持たないため、添字が一致するときは証明が変数でも再帰子を簡約できる。これが [K 規則のテスト](../test/context_test.rb) で扱う場面だ。

## 6　依存するフィールドと構造体 η

Pack が型 A と値 x : A を持つとする。p の第2フィールドの型を求めるには、第1フィールドの値が必要になる。

```text
p : Pack
├─ proj 0 p : Type
└─ proj 1 p : proj 0 p
               └── p が pack Nat 8 なら Nat に簡約
```

[infer_chain](../lib/checker.rb) は先行フィールドの位置へ射影式を代入する。p が未知でも型を求められる。逆に `pack (proj 0 p) (proj 1 p)` を p と比べると、[record_eta?](../lib/reduction.rb) が各フィールドを順に比較する。

## 7　商型で代表元の選び方を忘れる

ある関係 r で結び付いた元を同一視したいとき、Quot.mk で元を商へ送る。商から値を取り出すには、関係で結ばれた代表元のどちらを選んでも同じ結果を返すことを示す。

```mermaid
flowchart LR
  X["代表元 x"] -->|Quot.mk| Q["商の値 q"]
  Y["代表元 y"] -->|Quot.mk| Q
  X -->|f| FX["f x"]
  Y -->|f| FY["f y"]
  FX <-->|r x y なら等しいという証明| FY
  Q -->|Quot.lift| B["一意に決まる結果"]
```

| 操作 | 役割 |
|---|---|
| Quot.mk | 代表元を商へ送る |
| Quot.lift | f と整合性の証明を受け取ってデータを計算する |
| Quot.ind | 全代表元で成り立つことから、商の全要素での命題を示す |
| Quot.sound | 関係から商での等式を与える公理 |

[quotient.rb](../lib/quotient.rb) では、証拠が必要なことを lift の関数型に書き込む。型検査後の計算では `lift f h (mk a)` は `f a` になる。h の内容を実行する必要はない。Quot.sound が与える等式には証明が必要であり、異なる代表元を常に計算だけで同一視する規則はない。

[Cases.lean](../tools/Cases.lean) の liftZero はどの代表元にも 0 を返すため、整合性は反射律で示せる。[Ruby のテスト](../test/extended_test.rb) では関係を等式にして恒等関数を持ち上げる。証拠の代わりに恒等関数そのものを渡すと拒否される。

## 8　宇宙変数を含む型の比較

[levels.rb](../lib/levels.rb) の `leq?` は 公式カーネルの正規化規則を使って u ≤ v を判定する。imax a b は b が 0 なら 0、それ以外なら max a b となる。

```text
imax u v と max u v はいつ一致するか
├─ v = 0
│  ├─ u = 0  → 0 と 0
│  └─ u > 0  → 0 と u   ← 反例
└─ v > 0     → どちらも max u v
```

この図は値を代入した場合の意味を説明している。変数が残ったままの式をカーネルがどう比較するかは第34節で扱う。

## 9　相互定義を安全な宣言から隔離する

[environment.rb](../lib/environment.rb) の mutual は、まずグループ全体の型を既存の環境で検査する。次に全員の名前を登録してから本体を検査する。こうすれば、関数 a の本体から後続の関数 b を呼ぶことができる。

| 検査中の宣言 | safe を参照 | partial を参照 | unsafe を参照 |
|---|---|---|---|
| safe | 可 | 不可 | 不可 |
| partial | 可 | 可 | 不可 |
| unsafe | 可 | 可 | 可 |

相互に呼び続ける本体を通常の簡約で展開すると、型検査が終了しない可能性がある。教材では型と本体と参照制限を保存し、検査中の展開回数に上限を設ける。[境界テスト](../test/boundary_test.rb) では partial から unsafe を呼ぼうとしたときの拒否と、失敗した宣言名が再利用できることを確認する。

## 10　K 規則の添字が関数だったら

[etaIndexK](../tools/Cases.lean) では、仮定 h の型が「f と fun x ↦ f x は等しい」になる。Eq.rec で 7 をこの等式に沿って移すとき、証明 h は未知のままでよい。

```mermaid
flowchart TD
  A["Eq.rec の対象は証明変数 h"] --> B["コンストラクタ refl の添字 f を復元"]
  B --> C["実際の添字 fun x ↦ f x と比較"]
  C --> D["局所文脈から f の型 Nat → Nat を取得"]
  D --> E["新しい x に適用すると両辺とも f x"]
  E --> F["K 規則で初期値 7 を返す"]
```

両辺を弱頭正規形にしても、片方は変数、もう片方はラムダ式のままだ。そこで reduce_recursor は equal_terms? に文脈も渡す。文脈には h と f があり、さらに η 比較で x が加わる。[回帰テスト](../test/conversion_test.rb) ではこの例を Ruby の項から組み立て、公式 Lean が生成した証明項も別途 upstream.rb で検査する。

## 11　文字列の中のデータと証明

[utf8Bytes](../tools/Cases.lean) は「あ🍵」のバイト列が特定の7個の値になることを反射律だけで示す。二つの文字がなぜ7個の値になるのか、[strings.rb](../lib/strings.rb) の expand_string から追ってみよう。

```mermaid
flowchart TD
  S["文字列リテラル あ🍵"] --> C["List Char に展開"]
  C --> B["List.utf8Encode で ByteArray を作る"]
  C --> H["元の文字リストと Eq.refl で IsValidUTF8.intro を組み立てる"]
  B --> F["String.ofByteArray の第1引数"]
  H --> G["第2引数はそのバイト列の正当性の証明"]
  F --> A["ByteArray.data → Array.toList"]
  A --> U["あ は 227, 129, 130"]
  A --> V["🍵 は 240, 159, 141, 181"]
```

文字列は必要になったときだけ展開する。第2フィールドの型は第1フィールドの値に依存する。証明無関係性を使えるのは同じ命題の証明どうしなので、別のバイト列の正当性を示す証明を流用することはできない。[テスト](../test/string_test.rb) はこの誤りの拒否、空文字、途中にゼロを含む文字列も確認する。

文字リストの符号化を List.rec と自然数演算で進める仕組みは第35節で扱う。次章では UInt8 の内部をさらに BitVec と Fin まで追う。

## 12　固定幅整数の値と範囲の証明

[fixed_width.rb](../lib/fixed_width.rb) の install_uint は幅を受け取り、8、16、32、64 ビットの各整数型を同じ手順で登録する。たとえば UInt8.ofNat 259 の計算を追ってみよう。

```mermaid
flowchart TD
  U["UInt8.ofNat 259"] --> B["BitVec.ofNat 8 259"]
  B --> F["Fin 256 の値を作る"]
  F --> V["val は 259 % 256 = 3"]
  F --> H["isLt は 3 が 256 未満である証明"]
  V --> R["toBitVec.toFin.val で 3 を取得"]
```

Fin の第2フィールドの型は第1フィールドの値と上限に依存する。BitVec 16 と BitVec 8 は値が同じでも型が異なる。[境界テスト](../test/fixed_width_test.rb) は 16 ビットの値を UInt8.ofBitVec に渡すと拒否されることも検査する。

Char は UInt32 の値とその妥当性の証明を保持する。Char.ofNat は元の自然数を先に調べる。たとえば 4294967361 は 32 ビットに縮めると 65 になるが、Unicode の上限を超えているため結果は 0 になる。サロゲート範囲も 0 に変換する。

教材用の MiniLean.modPowBound は剰余が上限未満になることを表す補題で、型を信頼している。文字の妥当性は第130章の方法で証明を組み立てる。

## 13　宇宙変数の順番も検査する

二つの型 Sort u → Sort v と Sort v → Sort u に同じ値 u = v = 1 を代入すると、両方が Sort 1 → Sort 1 になり、誤りを見逃す。[Signature](../tools/signature.rb) は変数の名前を宣言順にそろえ、変数どうしの区別を残す。

```mermaid
flowchart TD
  A["Lean の宣言と宇宙変数の順序"] --> B["Export.lean が param・succ・max・imax を木として保存"]
  B --> C["宣言順に level0, level1 と改名"]
  C --> D["Ruby で型自体の整形式性を検査"]
  D --> E["Ruby の推論結果と定義的等価性を比較"]
  E --> F["順序が入れ替わった関数型を拒否"]
```

[テスト](../test/signature_test.rb) では同じ関数型を使い、宇宙変数の宣言順だけを反転させる。型の比較に加え、公式の proofIrrelFVar.lean については多相の証明本体も Ruby に渡す。

## 14　型の別名と正値性

[Cases.lean](../tools/Cases.lean) の Arbor には、Child Arbor と Ignore Arbor という二種類のフィールドがある。どちらにも Arbor という名前が書かれている。再帰呼び出しが必要なのはどちらだろうか。

```mermaid
flowchart TD
  A["フィールドの型を弱頭正規形にする"] --> B["Child Arbor → Nat から Arbor への関数"]
  A --> C["Ignore Arbor → Nat"]
  A --> D["Negative Arbor → Arbor から Nat への関数"]
  B --> E["引数 Nat に再帰なし。結果 Arbor に再帰あり"]
  E --> F["番号 i ごとの帰納法の仮定を追加"]
  C --> G["再帰なし。仮定を追加しない"]
  D --> H["引数側に Arbor があるため拒否"]
```

[recursive_domain](../lib/inductive.rb) は Π を一段開くたびに、その先の型を再び簡約する。引数の型に自分自身が現れるときは拒否する。結果の型から再帰が消えれば、その分岐は通常のフィールドとして扱う。

計算時の [reduce_recursor](../lib/recursor.rb) でも同じように Π を開く。型の検査だけを修正すると、子を選ぶ番号を渡せない。arborCompute では番号 i にラベル i を返す子を作り、5 番の子の結果が 5 になることを確認する。[拒否例](../test/positivity_test.rb) は負の位置に隠れた再帰が原因で検査が失敗し、仮登録も取り消されることを確認する。

## 15　長さを添字に持つ子の列

[Forest](../tools/Cases.lean) は、葉と、子を n 個持つ節からなる。節のフィールドは Row Forest n で、Forest が共通の要素型、n が節ごとに違う長さになる。空の列を長さ 1 として渡すと、節を作る段階で型検査が失敗する。

```mermaid
flowchart TD
  A["Forest.rec が節を受け取る"] --> B["Forest.rec_1 に長さ 2 と子の列を渡す"]
  B --> C["Forest.rec で先頭の葉を数える"]
  B --> D["Forest.rec_1 に長さ 1 と末尾を渡す"]
  D --> E["Forest.rec で次の葉を数える"]
  D --> F["長さ 0 の空列は 0"]
  C --> G["1 + (1 + 0) = 2"]
  E --> G
  F --> G
```

[nested.rb](../lib/nested.rb) は Row の引数を Forest まで固定する。この時点の型は Nat → Type なので、補助再帰子の結果を指定する関数も長さと列の両方を受け取る。cons の場合は先頭の木と末尾の列がそれぞれ帰納法の仮定を持つ。末尾の長さはコンストラクタの型から読み取る。

[テスト](../test/indexed_container_test.rb) は空列から子を一つずつ増やして補助再帰子を直接呼ぶ。葉の枚数と列の長さは一般には一致しない。たとえば子が二枚の葉を持つ節一つなら、列の長さは 1 で葉は 2 枚になる。

## 16　相互に参照する二つの容器

[教材の Grove](../tools/Cases.lean) は葉 tip と、奇数個の子を持つ fork からなる。奇数個の列 OddBag は先頭を取り出すと偶数個の列 EvenBag になる。偶数個の列には空列と、奇数個の列に一つ追加したものがある。

```mermaid
flowchart TD
  T["Grove.rec　木を調べる"] -->|fork| O["Grove.rec_2　奇数個の列"]
  O -->|先頭| T
  O -->|末尾| E["Grove.rec_1　偶数個の列"]
  E -->|空列| Z["葉の数は 0"]
  E -->|先頭| T
  E -->|末尾| O
```

fork の型には OddBag だけが現れる。それでも両方の型の分岐が必要になる。[add_container_group](../lib/nested.rb) は元の mutual ブロックを宣言順にたどり、EvenBag Grove と OddBag Grove を順に登録する。これで結果の型を指定する関数も、木、偶数個の列、奇数個の列の順に並ぶ。

[回帰テスト](../test/mutual_container_test.rb) では親に EvenBag を受け取る分岐も加える。同じ組を二度発見しても補助再帰子は二つだけになる。空列を奇数個の列の再帰子へ渡すと型検査で拒否される。

## 17　相互に参照する親とリスト

[treeCount](../tools/Cases.lean) では式 ExprTree と、式を並べるブロック BlockTree を同時に宣言する。式は単独の atom か、ブロックを包む wrap になる。ブロックの seq が式のリストを持つ。

```mermaid
flowchart TD
  A["ExprTree.rec"] -->|wrap| B["BlockTree.rec"]
  B -->|seq| C["ExprTree.rec_1"]
  C -->|cons の先頭| A
  C -->|cons の末尾| C
  C -->|nil| Z["0"]
  A -->|atom| U["1"]
```

リストを使うのは二番目の型だが、補助再帰子には最初に宣言した型の名前が付く。[discover_containers](../lib/nested.rb) は両方の宣言から容器を集める。[inductive](../lib/inductive.rb) が両方の型名を仮登録すると、補助型の型を推論できる。親二つと補助型一つがそろうと、三つの再帰子が同じ分岐を共有できる。

[回帰テスト](../test/mutual_parent_test.rb) ではリスト、ブロック、式のどこから数えても atom が二つになることを確認する。二番目の型で正値性検査に失敗した場合は、一番目の型とコンストラクタも取り消してから同じ名前で再登録する。

## 18　同じ型と同じ変数を区別する

F (A : Type) (x : A) という帰納型を考える。A と x は共通パラメータである。恒等関数 id を一つ挟むと、計算後の値は変わらない。それでも、どこに挟むかで宣言の受理結果は変わる。

```mermaid
flowchart TD
  A["コンストラクタの型を検査"] --> B{"x の型は A と定義的に等しいか"}
  B -->|"id A は A に簡約できる"| C{"戻り値の引数は同じ変数か"}
  B -->|"無関係な Nat"| D["拒否"]
  C -->|"F A x"| E["受理"]
  C -->|"F A (id x)"| D
```

[open_params](../lib/inductive.rb) は型が構文上一致しないとき、先行するパラメータを両側で束縛し直す。これで A を参照する型も文脈付きで比較できる。対して family_use は戻り値の引数を元の変数と直接照合する。ここで先に id x を計算すると、公式が拒否する宣言を受理してしまう。

[6件の比較例](tests.md) には相互帰納型も含めた。二つの型のパラメータを比較する場合も、型の定義的等価性が使われる。

## 19　変数を含む足し算

[公式カーネルとの比較](../tools/CompareNat.lean) では、n + 0 と n は定義的に等しい。一方、0 + n と n は変数 n のままでは定義的に等しくならない。加算の再帰を進める手がかりは右引数にある。後者の等式を一般に証明するには、たとえば n について帰納法を使う。

```mermaid
flowchart TD
  A["n + m の右引数を調べる"] -->|ゼロ| B["n"]
  A -->|後者 succ k| C["succ (n + k)"]
  A -->|未知の変数| D["ここで止まる"]
  C --> E["Nat.rec は後者の分岐を選べる"]
```

[nat_reduction.rb](../lib/nat_reduction.rb) は計算と比較で処理を分ける。計算では外側の succ を一段だけ見せる。比較では n + 100000 と succ (n + 99999) をそれぞれ基底 n と加算分 100000 に分解する。共通分を引くと n 同士の比較だけが残る。10万段の再帰は必要ない。

[テスト](../test/nat_reduction_test.rb) では加算分を 10 の 40 乗にしても、基底が違えば一致しないことを確認する。未知の変数を入れ替える交換法則はこの規則からは得られない。

## 20　定義をどちらから展開するか

[largeSame](../tools/Cases.lean) は largeAlias (10000000 + 0) と largePower 10000000 を比べる。largeAlias は largePower の略記で、largePower n は 2 の n 乗を返す。この等式を確認するために巨大な整数を作る必要はあるだろうか。

```mermaid
flowchart TD
  A["両辺の先頭を見る"] --> B["略記 largeAlias を先に展開"]
  B --> C["両辺が largePower の呼び出しになる"]
  C --> D{"引数は定義的に等しいか"}
  D -->|"10000000 + 0 と 10000000"| E["一致。べき乗は計算しない"]
  D -->|不一致| F["この引数比較の失敗を記録"]
  F --> G["本体を展開して結果を比較"]
```

[delta.rb](../lib/delta.rb) は略記、通常定義、不透明ヒントの順に展開する。通常定義どうしなら高さが大きい方を優先する。Ruby で定義するときは hint に :abbrev、整数、:opaque を渡せる。ヒントを省略した場合の高さは 0。Lean から取り込む定義には公式側が設定した値を使う。

引数の比較に失敗しても、呼び出し全体が異なるとは限らない。discardArg は入力を捨てて常に 7 を返す。引数が 2 と 3 でも本体を展開すれば同じ値になる。記録するのは引数から一致を示せなかったことだけで、この記録は最上位の型検査または比較が終わると消える。

[テスト](../test/delta_test.rb) ではレコードから関数を取り出す場合も確認する。片方が射影で他方が定義なら、先に射影で関数を取り出す。最後に hint が :opaque の定義は必要なら展開できるが、opaque: true の宣言は展開できないことも確認する。

### 宇宙レベルが違っても本体の展開で一致する例

次の定義は、どの型を渡しても `Nat` を返します。

```lean
def ProbeErase.{u} (_ : Type u) : Type := Nat
example : ProbeErase.{0} Nat = ProbeErase.{1} Type := rfl
```

左の `Nat` は `Type 0` に、右の `Type` は `Type 1` に属します。
Ruby の [unfold_pair](../lib/delta.rb) は、同じ通常定義の呼び出しが二つ並ぶと、
まず本体を展開せずに等しさを示せるか調べます。

```mermaid
flowchart TD
  A["同じ通常定義の呼び出し"] --> B{"この組で引数比較が既に失敗したか"}
  B -->|はい| G["両辺の定義を展開"]
  B -->|いいえ| C{"宇宙レベルが等しいか"}
  C -->|いいえ| D["呼び出しの組を失敗として記録"]
  C -->|はい| E{"最後の引数から順にすべて一致するか"}
  E -->|いいえ| D
  E -->|はい| F["展開せずに一致"]
  D --> G
  G --> H["この例は Nat と Nat なので一致"]
```

失敗の記録と、式全体の一致の記録は別々です。
[回帰テスト](../test/delta_test.rb) は両方が同時に成立し、左右を交換しても失敗の記録を
再利用できることを確認します。[公式版との比較](../tools/Limits.lean) では、
別名を経由して左右を入れ替えた組も同じ宣言に含めます。
両側のレベルが同じ場合、`max u v` と `max v u` の場合、`max u v` と `u` の場合の順に、
宣言の検査に必要な最小の heartbeat 上限は 15、47、55 です。

## 21　成功した比較を再利用する条件

[公式の type_checker.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) の succeeded_before と cache_success は、判定に成功した項のペアを記録する。Ruby の [ComparisonCache](../lib/comparison_cache.rb) では、変数を番号で表すため、左右の項に加えて文脈もキーに含める。

```mermaid
flowchart TD
  A["var 0 と var 1 を比較"] --> P["文脈は P の証明が二つ"]
  A --> N["文脈は Nat の変数が二つ"]
  P --> S["証明無関係性で一致"]
  S --> C["この文脈と項のペアを記録"]
  C --> R["同じ文脈で左右を入れ替えても再利用"]
  N --> D["文脈が違うので再検査"]
  D --> F["異なる自然数変数なので不一致"]
```

例えば P が 0 = 0 のとき、二つの証明のどちらを返すかは区別できない。一方、二つの自然数から一方を選ぶ関数では、0 と 1 を渡せば返り値が異なる。[公式版との比較](../tools/CompareNat.lean) はこの二つの場面を一つの関数の中に並べている。

引数だけの比較に失敗した記録は別の表に入れる。ハッシュ値が等しくても、項と文脈の組が違えば別のキーになる。[テスト](../test/comparison_cache_test.rb) では異なるキーのハッシュ値が実際に一致したことも確かめる。

## 22　型と本体で参照できる名前が違う理由

同じグループに型の別名 T と値 x を宣言する。T の本体は Nat とする。公式カーネルに直接渡すと、x の宣言した型に T を書く場合と、x の本体の中で T を使う場合とで結果が異なる。

```mermaid
flowchart TD
  A["グループ全員の型を旧環境で検査"] -->|"x の型に T を書いた"| B["T はまだ未登録。拒否"]
  A -->|"x の型は Nat"| C["全員の型と本体を仮登録"]
  C --> D["x の本体で T を使う"]
  D --> E["T を Nat に展開して型を比較"]
  E -->|全員が成功| F["登録を確定"]
  E -->|失敗または展開上限| G["型・本体・参照制限・展開優先度を復元"]
```

[直接比較](../tools/Safety.lean) の forward は x の本体で、T 型の値を受け取る恒等関数に 3 を渡す。T の宣言が後にあっても本体の検査時には展開できる。header では宣言の型そのものに T が現れるため、最初の段階で拒否される。

[実装](../lib/environment.rb) では mutual の delta_limit がグループの検査中に partial と unsafe の本体を展開できる回数を制限する。既定値は 10000。公式のハートビートとは単位が異なる。[テスト](../test/safety_test.rb) では上限を 8 に下げて循環参照を止め、失敗したグループの名前が再利用できることを確認する。

## 23　深い式と検査の中断

[with_limits](../lib/resources.rb) に渡す三つの設定は、異なる理由で検査を止める。

| 設定 | 何を検査するか | 例外 |
|---|---|---|
| max_rec_depth | 同時に開いている処理の深さ | DepthExceeded |
| max_heartbeats | 計算の累計ステップ | HeartbeatExceeded |
| cancelled | 呼び出し側からの中断要求 | Interrupted |

例えば f (g (h x)) の型を求めるとき、外側の関数から必要な引数型を調べ、内側から順に照合する。[infer_chain](../lib/checker.rb) はこの待ち行列を配列で表す。最後に積んだ型から取り出すため、Ruby のメソッドを一段ずつ再帰呼び出しする必要がない。

```mermaid
flowchart LR
  F["f の型を積む"] --> G["g の型を積む"]
  G --> H["h の型を積む"]
  H --> X["x の型を推論"]
  X --> A["h の引数型と照合"]
  A --> B["g の引数型と照合"]
  B --> C["f の引数型と照合"]
```

深さは内側へ進むと増え、戻ると減る。ステップ数は戻っても減らない。公式カーネルの深さ設定は内部で16倍される。設定が 1 の場合、Nat.succ を15段重ねると末尾の Nat.zero も含めて深さ16となる。もう一段加えると拒否される。

### 深さの設定が大きいほど早く失敗する場合

64 ビット環境で `Nat.toUSize` を通して `addDeclCore` に値を渡すと、下位 64 ビットが残る。
Ruby の整数にはこの幅がないので、[add_decl_core](../lib/declaration.rb) の入口でビット積を取る。
教材用の `with_limits` を直接使う場合はこの変換を通らない。
次に [Budget](../lib/resources.rb) で深さを 16 倍するとき、積が収まらなければ上限を解除する。

```mermaid
flowchart TD
  A["非負整数を渡す"] --> B["下位64ビットを取り出す"]
  B --> H["ハートビート上限はそのまま使う"]
  B --> D{"深さの上限が 2^60 以上か"}
  D -->|はい| Z["0 に設定して制限を解除"]
  D -->|いいえ| M["16 倍する。0 は無制限"]
```

`Nat.succ` を 48 段重ねた式で、もう一方の上限を 0 に固定して比べる。

| 渡す値 | 変換後 | 深さに指定した結果 | ハートビートに指定した結果 |
|---|---|---|---|
| 2⁶⁰ + 1 | 2⁶⁰ + 1 | 16 倍すると収まらず、制限解除で成功 | 未測定 |
| 2⁶⁴ | 0 | 成功 | 成功 |
| 2⁶⁴ + 1 | 1 | 深さ 16 を超えて失敗 | タイムアウト |

[Lean の測定](../tools/Limits.lean) と [Ruby の測定](../tools/limit_probe.rb) は
`WIDE` で始まる行を比較する。実際に消費するハートビート数が全式で一致するかは別の検証が必要になる。

```ruby
k.with_limits(max_rec_depth: 256, max_heartbeats: 100_000) do |budget|
  k.check(term, expected)
  puts budget.steps
end
```

数値設定の 0 はこの教材では無制限を表す。ハートビートは Ruby の型推論・簡約・比較などの処理回数で近似している。深い関数適用以外には Ruby 自体のスタック制限が残る。[回帰テスト](../test/resource_test.rb) では中断後に仮登録を取り消し、同じ名前を使えることも確認する。

## 24　推論した型に let が残る理由

`let A := Nat; fun x : A => x` の型は、計算すれば Nat → Nat になる。公式カーネルが推論直後に返す型には、まだ `let A := Nat` が残っている。関数の引数型と結果型が A を参照しているためだ。

```mermaid
flowchart TD
  A["let の型と値を元の文脈で検査"] --> B["型と値の組を文脈に追加"]
  B --> C["本体の型を推論"]
  C --> D["定数関数や引数を選ぶ関数を簡約"]
  D --> E{"結果の型が局所変数を参照するか"}
  E -->|はい| F["let を型に残す"]
  E -->|いいえ| G["let を取り除き、外側の変数番号を調整"]
```

[open_definitions](../lib/context.rb) は連続する定義を順に登録し、最後に同じファイルの `close_definitions` が内側から一つずつ閉じる。型の照合で A の値が必要になると、[whnf](../lib/reduction.rb) が保存した Nat を取り出す。型を推論する段階と、式そのものを計算する段階で let の扱いが異なる。

たとえば `let x := 0; let y : (fun _ : Nat => Nat) x := 0; y` では、y の型が一見 x に依存する。先頭の関数を簡約すると Nat だけが残り、x も y も不要になる。[テスト](../test/let_test.rb) には、この場合と、使用されない値でも型が間違っていれば拒否する場合を収めた。

## 25　宣言のどこが間違っているか

`let x : Nat := Nat.succ Nat; 0` を検査すると、結果は appTypeMismatch になる。let の値を検査している途中で、Nat.succ が自然数を要求する位置に型 Nat が来たことが分かる。外側の let や宣言の型不一致として報告すると、何を直すべきか分かりにくい。

```mermaid
flowchart TD
  A["宣言名を確認"] -->|登録済み| B["alreadyDeclared"]
  A -->|新しい名前| C["型の中の変数を調べて型を検査"]
  C --> D["本体の中の変数を検査"]
  D -->|未解決変数あり| E["declHasMVars"]
  D -->|未解決変数なし・自由変数あり| F["declHasFVars"]
  D -->|閉じた項| G["本体の型を推論"]
  G -->|関数の引数型が不一致| H["appTypeMismatch"]
  G -->|推論成功| I["宣言した型と比較"]
  I -->|不一致| J["declTypeMismatch"]
  I -->|一致| K["登録"]
```

[診断の実装](../lib/diagnostics.rb) では木を配列で走査する。自由変数が見つかっても探索を続け、未解決変数があればそちらを優先する。次の例はリポジトリ直下の irb で試せる。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms
k = MiniLean::Prelude.new
begin
  k.declare("bad", const("Nat"), app(const("Nat.succ"), const("Nat")))
rescue MiniLean::Error => error
  p error.kind               # :appTypeMismatch
  p error.details[:expected] # ["const", "Nat", []]
  p error.details[:actual]   # ["sort", 1]
end
```

[回帰テスト](../test/diagnostic_test.rb) では、証明を省略した定理が環境に残らないことも確認する。公理を意図的に導入する declare と、証明項を要求する theorem を区別する。

## 26. 空の環境から Init.Prelude を組み立てる

[Module.lean](../tools/Module.lean) は Lean が読み込んだモジュールのうち Init.Prelude を選び、
定数ごとに型・本体・参照先を出力する。[ModuleReplay](../tools/module_replay.rb) は
Ruby の空の Checker から始める。例えば A の本体が Z を参照しているとき、名前順では
A が先に来る。そこで visit("A") の途中で visit("Z") を呼び、Z の検査を先に終える。

~~~mermaid
flowchart TD
  A["visit で名前を受け取る"] --> B{"結果を記録済み？"}
  B -->|はい| C["記録を返す"]
  B -->|いいえ| D["相互帰納型や再帰定義をグループにまとめる"]
  D --> E["グループ外の参照先を先に検査する"]
  E -->|失敗・見つからない・循環| F["blocked と直接の原因を記録"]
  E -->|すべて登録済み| G{"宣言の種類"}
  G -->|定義・定理など| H["型と本体を検査"]
  G -->|帰納型| I["型と各分岐を調べて rec を生成"]
  G -->|コンストラクタ・rec| J["生成済みの型と公式の型を照合"]
  G -->|公理| K["型を検査し assumed と記録"]
  G -->|商型| L["基本宣言を登録して型を照合"]
~~~

### Lean.Syntax に二つの補助再帰子が必要な理由

Lean.Syntax.node は複数の子を Array で保持する。node の型を読むだけでは、
Array の内部で子がどう並ぶかは分からない。Array.mk の型パラメータに Lean.Syntax を
代入すると、初めて List が現れる。そこで [discover_containers](../lib/nested.rb) は
見つけた容器を配列に追加し、追加分のコンストラクタも順に調べる。

~~~mermaid
flowchart LR
  A["Lean.Syntax.node"] --> B["Array Lean.Syntax"]
  B -->|Array.mk の引数| C["List Lean.Syntax"]
  C -->|nil| D["子なし"]
  C -->|cons の先頭| E["Lean.Syntax"]
  C -->|cons の残り| C
  A -.-> F["Lean.Syntax.rec"]
  B -.-> G["Lean.Syntax.rec_1"]
  C -.-> H["Lean.Syntax.rec_2"]
~~~

cons の残りはすでに調べた List Lean.Syntax と同じ型なので、新しい補助再帰子は作らない。
この例では三つの再帰子の型を公式宣言と照合する。すべての入力で簡約結果まで一致するかは別の検査が要る。

### 失敗を伝える

`ruby tools/module_replay.rb --negative` は正常時の検査後、メモリ上で Nat.mul_pos の
証明を Sort 0 に差し替える。Sort 0 自体の型は Sort 1 であり、乗算の正値性を述べる
命題とは一致しない。Nat.mul_pos を failed とし、それを必要とする宣言を blocked とする。
後続の宣言を調べるときは、blocked の次に記録された名前をたどると最初の失敗が分かる。

## 27. 複数のモジュールから一つの環境を作る

[Module.lean](../tools/Module.lean) は指定したモジュールから import を逆向きにたどる。
例えば Init.Core を選ぶと、次の六つが必要になる。矢印の先が先に読み込まれる。

~~~mermaid
flowchart LR
  A["Init.Core"] --> B["Init.SizeOf"]
  A --> C["Init.Tactics"]
  B --> C
  B --> D["Init.Notation"]
  C --> D
  D --> E["Init.Coe"]
  E --> F["Init.Prelude"]
~~~

Init.Tactics には二つの経路で到達できる。Lean 側はモジュール名を集合に入れ、
各モジュールを一度ずつ出力する。それでも別々のモジュールが同名の補助定理を生成する
ことがある。Ruby 側の `merge_modules` は同一モジュール内の重複を拒否する。
独立したモジュール間で同名の宣言を見つけたときは、次の手順で照合する。

### 同じ名前の宣言を読み込める条件

```mermaid
flowchart TD
  A["同名の宣言が二つ"] --> B{"宇宙パラメータ列と型が一致するか"}
  B -->|いいえ| X["重複エラー"]
  B -->|はい| C{"宣言の組み合わせ"}
  C -->|定理同士| D{"同じ宣言グループか"}
  D -->|はい| E["両方の証明を検査し、後の証明を採用"]
  D -->|いいえ| X
  C -->|定理と公理| F{"単独の定理と安全な公理か"}
  F -->|はい| G["定理を採用して証明を検査"]
  F -->|いいえ| X
  C -->|公理同士| H{"安全性が同じで、命題の形を確認できるか"}
  H -->|はい| I["後の公理を採用"]
  H -->|いいえ| X
  C -->|その他| X
```

型の比較では引数の表示名と暗黙指定を無視する。`∀ (P : Prop), P → P` と
`∀ {Q : Prop}, Q → Q` は、どちらも束縛変数の番号が同じである。
一方、定義を展開すれば等しくなる型でも、構造が異なればここでは拒否する。

公理同士では、`axiom Holds : Prop → Prop` が先にあるとして
`axiom claim (P : Prop) : Holds P` の重複を考えよう。
外側の Π を外すと `Holds P` が残る。引数が一つなので、`Holds` の型から
Π を一つ外し、結果が `Prop` であることを確認する。
これに対し、`axiom shared : Prop` は命題そのものを導入する。
その型は `Sort 0` であり、先頭に述語の定数がないため同じ検査には通らない。
この判定を [ImportConflicts](../tools/import_conflicts.rb) で追える。

### 型の計算をどこまで再利用できるか

List.beq.eq_def の証明では、同じ関数適用の型を何度も調べる。
[ComparisonCache](../lib/comparison_cache.rb) の @types は、型を計算できたときだけ結果を記録する。
次の二つの式はどちらも Ruby では app(var(0), nat(1)) と表せる。

~~~mermaid
flowchart TD
  A["直近の変数を 1 に適用"] --> B{"どの文脈で調べる？"}
  B --> C["f が Nat → Nat"]
  B --> D["f が Nat → Bool"]
  C --> E["f 1 の型は Nat"]
  D --> F["f 1 の型は Bool"]
~~~

項だけをキーにすると、先に調べた Nat を二度目にも返してしまう。
そこで Hash のキーを [term, context] にする。外側の check または equal_terms? が
終わると記録を破棄するので、異なる宣言の検査に古い結果を持ち越さない。
[テスト](../test/comparison_cache_test.rb) では推論が例外で終わった場合の再試行も確認する。

## 28. 関数の引数をそろえてから計算する

Char.toLower の証明では、32 ビット符号なし整数の演算を自然数に戻す過程で
4,294,967,328 という数が現れる。これを一段ずつ再帰していたら、証明の検査だけで
スタックを使い切る。そこで公式モジュールを読むときは [whnf_core](../lib/kernel_reduction.rb)
が関数の先頭と引数の列を分ける。spine は入れ子の関数適用を左にたどる経路を指す。

例えば、構造体 op の第 0 フィールドに加算関数が入っている場合を追ってみよう。

~~~mermaid
flowchart TD
  A["app(app(op.0, x), y)"] --> B["先頭は op.0、引数は x と y"]
  B --> C["射影を簡約して Nat.add を取り出す"]
  C --> D["引数を戻して Nat.add x y を調べる"]
  D --> E{"y は数値か"}
  E -->|いいえ| F["登録済みの定義で簡約を続ける"]
  E -->|はい| G{"x も数値か"}
  G -->|はい| H["Ruby の整数で加算する"]
  G -->|いいえ| I["y が 0 なら x、正なら succ を一段出す"]
~~~

x が変数で y が 4,294,967,328 なら、結果は succ (x + 4,294,967,327) になる。
内側の和はそのまま残す。弱頭正規形を求める目的は、一番外の形を決めることだからだ。
[回帰テスト](../test/spine_reduction_test.rb) ではこの式を 100 ステップ以内で簡約する。

### 検査済みの項の型を使う

[通常の infer](../lib/checker.rb) は f x の型を求めるとき、x の型と f の引数型を照合する。
一方、検査済みの項の等価性を調べている途中で、同じ証明を何度も検査する必要はない。
非公開の known_type は f の型が Π (a : A), B a なら B x を返す。引数自体の検査を
省略した結果を、通常の型推論の成功として記録してはいけない。そこで二つの入口を分ける。

[ComparisonCache](../lib/comparison_cache.rb) も推論結果と弱頭正規形を別の Hash に記録する。
どちらも項と局所文脈をキーにする。項と文脈には第32節で説明する番号を振り、深い木も反復処理でたどる。

## 29. なぜ 2 の 3 乗がサイズ制限にかかるのか

[公式の type_checker.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp)
は、極端に大きな整数を計算する前に必要な容量を見積もる。
[対応する Ruby コード](../lib/nat_size.rb) では、64 ビット環境での 1 ワードを 8 バイトと数える。
既定の上限は 128 MiB。以下では境界を見やすくするため、上限を 16 バイトにする。

~~~mermaid
flowchart TD
  A["Nat.pow 2 n"] --> B["底の 2 は 1 ワードで 8 バイト"]
  B --> C["見積もりは 8 × n バイト"]
  C --> D["n が 2 なら 16 バイト"]
  C --> E["n が 3 なら 24 バイト"]
  D --> F["上限以内なので計算して 4 を返す"]
  E --> G["上限を超えるので計算前に拒否"]
~~~

答えの 8 は 1 ワードに収まるが、計算前の上界は 24 バイトになる。
底が 0 または 1 の場合は値が大きくならないため、指数が符号なし 32 ビットに収まることだけを調べる。
左シフトは別の見積もりを使う。値が 0 なら何ビットずらしても 0 なので、そのまま返せる。

| 検査対象 | 上限が 16 バイトのときに通る例 | 拒否する例 |
|---|---|---|
| 入力の自然数 | 2¹²⁸ − 1 | 2¹²⁸ |
| べき乗 | 2² | 2³ |
| 左シフト | 1 を 63 ビット | 1 を 64 ビット |

[公式側の比較用コード](../tools/NatSize.lean) は、入力には addDeclCore を、計算には
Kernel.isDefEq を使う。比較結果が false でも比較自体は正常に終了している。
そこで Ruby 版も、比較が例外を出したかどうかを照合する。

## 30. 商型の登録にはどのような Eq が必要か

Ruby の Hash に Eq というキーがあるだけで、等式の規則を使ってよいだろうか。
[公式の quot.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/quot.cpp)
は商型を初めて登録するときに、Eq 自身とそのコンストラクタを検査する。
[Ruby の check_equality_family](../lib/quotient.rb) では Eq.rec の分岐表を使って、
帰納型として登録された Eq のコンストラクタを探す。

~~~mermaid
flowchart TD
  A["商型の登録を要求"] --> B{"登録済み？"}
  B -->|はい| C["今の環境をそのまま返す"]
  B -->|いいえ| D{"Eq は宇宙変数が一つの帰納型か"}
  D -->|いいえ| E["変更せず拒否"]
  D -->|はい| F{"Eq の型と唯一の分岐の型が期待する形か"}
  F -->|いいえ| E
  F -->|はい| G["環境の複製に Quot、mk、lift、ind を登録"]
  G -->|同名の定数がある、または中断| H["元の環境を復元"]
  G -->|すべて成功| I["商型の計算規則を有効にする"]
~~~

期待する Eq の型は (α : Sort u) → α → α → Prop である。次に唯一の
コンストラクタの型を調べる。以下では α と x を束縛した後の結論だけを比較してみよう。

| コンストラクタ名 | 結論 | 商型の登録 |
|---|---|---|
| Eq.refl | Eq α x x | 受理 |
| Eq.otherName | Eq α x x | 受理 |
| Eq.otherName | Eq α x ((fun y => y) x) | 拒否 |

最後の式も β 簡約すれば Eq α x x になるが、ここでは式の構造を直接照合する。
この例は [Quotient.lean](../tools/Quotient.lean) の beta として実行できる。

Quot.sound は商型の計算規則とは別に導入される公理である。公式の quotDecl に対応するのは
`install_quotient(include_sound: false)`。教材用 Prelude は初期化の際にこの公理も用意する。
[回帰テスト](../test/registration_test.rb) では最後の Quot.ind だけを先に登録しておき、
衝突したときにそれ以前の三宣言が残らないことを確かめる。

## 31. 帰納型の検査中に見える名前

Stage.first を先に書いたとする。Stage.next の引数型に
`(fun _ : Stage => Nat) Stage.first` と書けば、計算後には Nat になる。
しかし、式の型検査には Stage.first の宣言が必要になる。
[check_constructors](../lib/inductive.rb) は、この時点では Stage だけを見えるようにする。

~~~mermaid
flowchart LR
  A["型名 Stage を登録"] --> B["first の型を検査"]
  B --> C["検査結果を pending に保存"]
  C --> D["next の型を検査"]
  D -->|first を参照| E["未知の名前として拒否し復元"]
  D -->|成功| F["全分岐を環境にまとめて追加"]
  F --> G["再帰子 Stage.rec を生成"]
~~~

再帰子の motive が任意の Sort に値を返せる場合、[fresh_output_level](../lib/recursor.rb)
が新しい宇宙変数を一つ選ぶ。宣言で u と u_1 を使っていれば u_2 が選ばれる。
また、Ruby の配列 `[:succ, :succ]` は「succ という宇宙変数の次のレベル」を表す。
[replace_level](../lib/levels.rb) は先頭の演算子を残し、引数の変数だけを置換する。

相互帰納型ではもう一つ条件がある。結果の宇宙が 0 になり得る場合、各型に
コンストラクタが一つ以下でも除去先は Prop に限られる。次の表では二つの型を同時に宣言し、
先頭の型にだけ引数のないコンストラクタを一つ与えた。

| 結果の宇宙 | 元の宇宙引数の個数 | 再帰子の宇宙引数の個数 |
|---|---:|---:|
| Prop | 0 | 0 |
| Type | 0 | 1 |
| Sort w | 1 | 1 |

Sort w では w が 0 の場合も許すため、再帰子に新しい宇宙引数は増えない。
[公式カーネルに直接渡す例](../tools/Parameters.lean) と [Ruby 版](../tools/parameter_probe.rb) を比べてみよう。

## 32. 同じ部分式を一度だけ記録する

式 f x を二度使って g (f x) (f x) を作る。
[TermTable.lean](../tools/TermTable.lean) は子から先に式を記録し、二度目の f x には
同じ番号を使う。これを有向非巡回グラフ（DAG）と呼ぶ。

~~~mermaid
flowchart TD
  A["5　関数適用"] --> B["4　関数適用"]
  A --> C["2　f x"]
  B --> D["3　g"]
  B --> C
  C --> E["0　f"]
  C --> F["1　x"]
~~~

[Signature](../tools/signature.rb) は参照番号を Ruby の配列の添字として使う。
例えば 5 番の行は ["app", ["ref", 4], ["ref", 2]] になる。
参照できるのはすでに読んだ行だけである。Ruby で -1 は末尾を意味するので、負の番号も明示的に拒否する。

### 変数の置換には深さも必要になる

同じ var(0) が関数の外と λ の内側に現れるとき、外の変数だけを 3 に置換したい。
外の var(0) は置換対象で、内の var(0) は λ の引数である。
[map_vars](../lib/terms.rb) は深さごとに別の Hash を使い、同じ深さで再び訪れた
オブジェクトだけに前の答えを使う。[TermIndex](../lib/term_index.rb) は型検査中に
別々に作られた配列も子の番号と演算子が一致すれば同じ番号にする。
型推論の結果には局所文脈の番号も含める。[回帰例](../test/sharing_test.rb) では
同じ子を左右に置く操作を40回繰り返す。共有を解くと葉が2の40乗個になるが、元のノードは41個しかない。

### 同じ定理に異なる証明がある場合

別のモジュールが同名の補助定理を生成する場合、宣言内容が完全に一致すれば一度だけ調べる。
証明が異なる場合、[ModuleReplay](../tools/module_replay.rb) は両方の証明が参照する
宣言を先に検査する。宇宙変数名をそろえて命題の構造が一致するか調べ、
どちらの証明も同じ命題の型検査に通った後で名前を登録する。
一つでも失敗すれば定理を登録しない。定義の本体にはこの扱いを適用しない。

## 33. 型を覚えておくときに区別すること

大きな証明では、同じ式が別々の λ の内側に現れる。
例えば Nat.succ 0 は、周りに引数がいくつあっても値が変わらない。
一方、Nat.succ (var 0) の値は、直近の束縛に何を与えたかで変わる。

~~~mermaid
flowchart TD
  A["部分式の番号を取得"] --> B{"どこかに var がある？"}
  B -->|ある| C["式の番号と文脈の番号を使う"]
  B -->|ない| D["式の番号だけを使う"]
  C --> E{"通常の検査で型が確定済み？"}
  D --> E
  E -->|はい| F["型を再利用"]
  E -->|いいえ| G{"呼び出し元は？"}
  G -->|infer| H["引数も検査して types に記録"]
  G -->|検査済みの項の比較| I["必要な型だけ求めて known に記録"]
~~~

[TermIndex](../lib/term_index.rb) は子の番号を求めるときに var の有無も記録する。
λ 内部で束縛された var も検出するため、文脈を省ける場合の一部では文脈を残す。
自由変数 fvar はそれぞれ固有の識別子を持ち、記録を共有するのは同じ検査の間だけである。

[ComparisonCache](../lib/comparison_cache.rb) の types と known を分ける理由を、
Nat.succ Prop で考える。Nat.succ の戻り値だけを見れば Nat と答えられるが、
Prop は自然数ではない。known の答えで引数検査を済ませると、この誤りを見逃す。
[回帰テスト](../test/comparison_cache_test.rb) はこの順序で二つの入口を使い、拒否を確認する。

[関数適用の型推論](../lib/checker.rb) では f (g x) を調べる間、
f が期待する型を pending に置いて g x へ進む。g x の検査が済んでいれば、
その型を使って f の引数の検査に戻れる。初めて調べる場合は x を検査し終えてから
g x の型を記録する。

## 34. 数値の一致と宇宙レベルの等価判定

次の二式に u と v の具体的な値を入れてみよう。

~~~text
A = imax u v
B = imax (max u v) v
~~~

v が 0 なら両式とも 0。正ならどちらも max u v になる。
ところが、変数を残して Sort A と Sort B を Lean 4.37.1 の Kernel.isDefEq に渡すと false が返る。
この違いを追うには、[levels.rb](../lib/levels.rb) の normal を読むとよい。

~~~mermaid
flowchart TD
  A["宇宙式の外側の succ を数える"] --> B{"残った演算子"}
  B -->|max| C["各項の基底と加算分を調べる"]
  C --> D["同じ基底なら大きい加算分だけを残す"]
  B -->|imax| E["左右をそれぞれ正規化する"]
  E --> F{"右辺が必ず正か"}
  F -->|はい| G["max を組み立てる"]
  F -->|いいえ| H["右辺が 0 なら 0。ほかの簡約規則も試す"]
  H --> I["簡約できなければ imax を残す"]
~~~

A と B の右辺 v は 0 の可能性があるので、どちらの imax も残る。
左辺は u と max u v で異なる。式の形が違うため、変数を残した判定では一致しない。
一方、関数型の宇宙を計算するときは、imax を作る時点で右辺が必ず正なら max を使う。
この二つの段階を区別する理由は、[公式の level.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.cpp)
の mk_imax と normalize に対応している。

## 35. 末尾が分からなくても文字列を読めるのはなぜか

### Ruby のバイト列から Lean の文字列へ

`File.binread` でファイルを読むと、Ruby は文字コードを
`ASCII-8BIT` として扱う。そのまま `codepoints` を呼ぶと、
絵文字のバイトが一つずつ別の文字として数えられる。
[string](../lib/binders.rb) を通してから式に組み込もう。

~~~mermaid
flowchart TD
  A["バイト列 41 00 F0 9F 8D B5"] --> B["複製して UTF-8 として読む"]
  C["UTF-16LE など文字コード付きの文字列"] --> D["UTF-8 に変換"]
  B --> E{"有効な UTF-8 か"}
  D --> E
  E -->|はい| F["A、NUL、🍵 の3文字"]
  E -->|いいえ| G["MiniLean::Error"]
  F --> H["Char.ofNat に渡す数は 65、0、127861"]
  H --> I["String.ofList に渡す"]
~~~

NUL は文字列の途中にも置ける。文字を合成したり、無効なバイトを
代替文字に置き換えたりすると、比較の結果が変わってしまう。
配列で式を直接書く場合は、検査済みの UTF-8 文字列を使う。

`ruby tools/def_eq_probe.rb` の `UTF8INPUT` は Lean の
`String.fromUTF8?` と入力の可否を照合する。空文字列の結果は
`true []`、不正な入力は `false []` になる。
`DEFEQ string.nul` はさらに、カーネルが文字列リテラルを
上図の文字リストと等しいと判定することを確かめる。

### 先頭の文字を展開する

文字リスト xs の先頭に「茶」を一文字加える。xs の内容が決まる前に、
UTF-8 の先頭 3 バイトが E8 8C B6 だと分かるだろうか。

~~~mermaid
flowchart TD
  A["String.ofList に 茶 :: xs を渡す"] --> B["String.ofByteArray"]
  B --> C["第0フィールド　List.utf8Encode"]
  B --> D["第1フィールド　元のリストと等式の証明"]
  C --> E["ByteArray.mk と Array.mk を開く"]
  E --> F["List.map で各文字をバイト列にする"]
  F --> G["List.flatten で各列をつなぐ"]
  G --> H["E8 :: 8C :: B6 :: 残り"]
  H --> I["残りは xs を符号化した列と等しい"]
~~~

[文字列の定義](../lib/strings.rb) で encode_char を読むと、文字の符号位置に応じて
1、2、3、4 バイトのどれを使うかを `ite` で選んでいる。
茶の符号位置は U+8336、十進数では 33590。3 バイトの場合を計算してみよう。

| 場所 | 取り出す値 | 接頭部を加えた結果 |
|---|---|---|
| 先頭 | 33590 ÷ 4096 の整数商は 8 | 0xE0 + 8 = 0xE8 |
| 中間 | 33590 ÷ 64 の整数商を 64 で割った余りは 12 | 0x80 + 12 = 0x8C |
| 末尾 | 33590 を 64 で割った余りは 54 | 0x80 + 54 = 0xB6 |

byte_sequence は末尾側から値を計算して List.cons で先頭に追加する。
[リストの定義](../lib/list_operations.rb) では List.rec の再帰結果を rest と呼ぶ。
List.append は先頭のリストが空になるまで、先頭要素を rest の前に置く。
このため最初の文字のバイトを取り出す間は、xs の要素を読み取る必要がない。

先頭の文字そのものが変数なら、何バイト必要かはまだ決まらない。
この場合は `Bool.rec` に 5 個の引数を渡した式が残る。[回帰テスト](../test/utf8_test.rb) では
この式の型が List UInt8 であることと、文字列の第1フィールドが正しい型の証明であることも調べる。

### 条件分岐に証明が必要な理由

最初の条件を `p = (n ≤ 127)` とする。Ruby の `if` では真偽値だけで分岐できる。
Lean の `dite` では、選んだ枝の中で「なぜその枝に入れたか」も使える。
そこで [Decidable](../lib/decisions.rb) は、判定結果とそれに対応する証明を一緒に持つ。

```mermaid
flowchart TD
  A["Nat.decLe n 127"] --> B["decide は Nat.ble n 127"]
  A --> C["reflects_decide は判定に対応する証明"]
  B --> D{"Bool.rec が選ぶ枝"}
  D -->|true| E["p の証明を受け取り 1 バイトを返す"]
  D -->|false| F["¬p の証明を受け取り次の上限を調べる"]
  C --> E
  C --> F
  D -->|未確定| G["判定と証明を含む式を残す"]
```

`Bool.rec` の第 1 引数は、真偽値 b に応じて戻り値の型を決める関数である。
ここでは `Bool.Reflects b p → List UInt8` を返す。
第 2、3 引数は偽と真の枝、第 4 引数は判定結果、第 5 引数は証明である。
`ite` は、証明を受け取っても使わない関数を `dite` に渡す。

#### 比較の証明を読む順番

1. `nat_comparison_proof` は左辺が 0 の場合、`0 ≤ 0` から右辺を一つずつ増やす。
2. 左辺が正で右辺が 0 の場合、`lower_successors` は不等式の証明を仮定して矛盾を導く。
3. 両辺が正なら、`lift_reflection` は一つずつ小さい数の判定を利用する。
   真の場合は両辺を一つ増やす。偽の場合は、大きい方の不等式を仮定して両辺を一つ減らすと、帰納法の仮定に反する。

`ruby tools/utf8_probe.rb` の `UTF8OPEN` 行は、公式カーネルで得た引数の数と各部分の先頭の定数を、
Ruby の教材用環境および公式宣言を読み込んだ環境と照合する。

### 未確定の文字を式全体で比較する

同じ試験の `UTF8TREE` 行は、未知の定数 `unknownChar : Char` を符号化したときの
弱頭正規形を、分岐の内側まで比較する。たとえば 2 バイト列の先頭では、
符号位置 n から `(n / 64) % 32 + 192` を計算する。Lean の項には、演算の意味を
決める辞書も引数として現れる。

```mermaid
flowchart TD
  N["符号位置 n"] --> D["HDiv.hDiv"]
  A["OfNat.ofNat で作った 64"] --> D
  B["instHDiv Nat Nat.instDiv"] --> D
  D --> M["HMod.hMod で 32 を法とする余りを取る"]
  M --> P["HAdd.hAdd で 192 を加える"]
  R["結果型 Nat に borrowed 注釈"] --> P
  P --> U["UInt8.ofNat で先頭バイトに変換"]
```

[numeric_classes.rb](../lib/numeric_classes.rb) は `Nat.instDiv` に自然数の除算を入れ、
`instHDiv` で左右の引数型と結果型を指定できる辞書に変換する。
[strings.rb](../lib/strings.rb) の `byte_operation` は、この辞書と数値を使って式を組み立てる。
たとえば n が 162（¢）なら、整数商は 2、余りは 2、先頭バイトは 194（0xC2）になる。

[比較処理](../tools/utf8_probe.rb) は、束縛変数の表示名だけを除く。
たとえば `fun x => x` と `fun y => y` はどちらも本体が変数番号 0 なので一致する。
変数番号、暗黙指定、宇宙レベル、注釈、辞書の名前が異なれば不一致になる。
この試験で比較するのは 1 文字を符号化する式であり、参照先の定義の本体までは展開しない。

## 36. 型エラーの場所から変数をたどる

[診断テスト](../test/diagnostic_test.rb) の例では、局所定義 `x := 2` の下で
`fun (n : Nat) (A : Type) => Nat.succ A` に相当する項を調べる。
`Nat.succ` は自然数を要求するが、渡された A は型なので検査に失敗する。

```mermaid
flowchart TD
  X["assuming で x を登録"] --> N["n を束縛"]
  N --> A["A を束縛"]
  A --> E["Nat.succ に var(0) を渡して失敗"]
  E --> C["error.context は先頭から Type, Nat"]
  E --> L["error.locals に x の型 Nat と値 2 を保存"]
  L --> R["assuming が終了し検査器から x を削除"]
```

`error.context[0]` は一番内側の A の型、`error.context[1]` は n の型を表す。
外側の infer も同じ例外を受け取る。そこで文脈を上書きすると var(0) が
n を指すように見えてしまうため、[capture_context](../lib/diagnostics.rb) は
最初の一度だけ記録する。配列とハッシュの中の項は検査器と共有している。

## 37. 宇宙引数を宣言するときと使うとき

[Prelude](../lib/prelude.rb) の自然数の宣言には、ゼロと後者の型だけを書く。
[帰納型の処理](../lib/recursor.rb) が生成する `Nat.rec` には、計算結果を
どの宇宙に置くかを指定する引数が一つある。たとえば自然数を2倍にする
[テスト](../test/checker_test.rb) は結果が Nat なので `const("Nat.rec", 1)` を使う。

```mermaid
flowchart TD
  N["Nat.zero と Nat.succ の型"] --> R["Nat.rec の型を生成"]
  R --> C["C は Nat → Sort u"]
  C --> P["u = 0 なら各 n の命題 C n を証明"]
  C --> D["u = 1 なら各 n のデータ C n を計算"]
  C --> E["引数の省略は個数の不一致"]
```

定理にも宇宙引数を持たせられる。例として `∀ (α : Sort u) (x : α), x = x`
を考えよう。u が変わっても等式は命題なので、定理全体の型は Prop になる。
Ruby では `theorem("refl", type, proof, levels: [:u])` と登録する。

```mermaid
flowchart LR
  A["u を一時的に宣言"] --> B{"型は命題か"}
  B -->|はい| C{"すべての証明が型に合うか"}
  B -->|いいえ| F["登録せずに例外"]
  C -->|いいえ| F
  C -->|はい| S["宇宙引数と型を登録"]
  S --> I["利用時に u を置換"]
```

別のモジュールから同名の定理が届くことがある。証明を検査する前に定理を
登録すると、その定理自身を証明として使えてしまう。[環境](../lib/environment.rb)
は全証明が通るまで登録を待つ。登録後は選択した証明を本体として保存し、
簡約時に利用側の宇宙引数を代入する。
この二つの性質は[診断テスト](../test/diagnostic_test.rb)で確認できる。

### 同じ定理に二つの証明が届いたら

Lean 4.37.1 の `Init` を読み込むと、`List.take.eq_def` が二度現れる。
検査用ファイルの出力順では `TakeDrop` が先だが、利用側のモジュール表では
`Impl` が先になる。ここでの番号はこの読み込み方での配列の添字である。

```mermaid
flowchart TD
  I["267  Init.Data.List.Impl"] --> O["出所は先に現れた 267"]
  I --> V["両方の証明を同じ命題に対して検査"]
  T["272  Init.Data.List.TakeDrop"] --> V
  V -->|どちらか失敗| F["登録しない"]
  V -->|両方成功| P["後から届いた 272 の証明を保存"]
  O --> E["利用側の環境"]
  P --> E
```

[ModuleExport](../tools/module_export.rb) は本体の見える候補を利用側の番号で比べる。
[ModuleReplay](../tools/module_replay.rb) は採用しなかった証明の依存先も集めて
検査する。Lean 側で記録する `differentProof` は選択結果の照合にだけ使う。
この印を見て候補を選ぶと、Ruby が誤った順序を使っても検出できない。

### 公開用の環境ではどの証明が見えるか

`List.drop.eq_def` には別々のモジュールが作った証明がある。
ここでは `Init.Data.Array.GetLit` を公開し、`Init.Data.List.TakeDrop` は
内部だけで使う。どちらも同じ命題の証明なので、型だけを比べても違いは分からない。

```mermaid
flowchart TD
  A["GetLit の証明"] --> C["同じ命題に対して両方を型検査"]
  B["TakeDrop の証明"] --> C
  C -->|両方成功| D["内部用の候補は両方"]
  C -->|両方成功| E["公開用の候補は GetLit だけ"]
  D --> F["内部の検索とカーネルの簡約は TakeDrop"]
  E --> G["公開用の検索は GetLit"]
```

Ruby の `ModuleExport#proof_source` は内部用と公開用で別々に候補を集める。
`ModuleReplay` は選んだ結果を、公式 Lean の `setExporting false` と
`setExporting true` で得た証明にそれぞれ照合する。公開側の比較結果は
`differentPublicProof` に記録する。公開する証明が内部と違うときは、
検査する候補の配列に対する添字を `exported_alternative` として渡す。
添字が 0 でも Ruby の条件式では真になるので、先頭の候補も正しく選べる。

`find_exported_constant` が返すのは公開用の証明を入れた複製である。
`set_exporting(true)` の後でも `to_kernel_env` で取得する環境には
内部用の証明が残る。この違いは `ruby test/module_replay_test.rb -n /public_and_internal/`
で試せる。

### 公開する型の引数名はどこから来るか

次の二つの宣言を別々のモジュールに置く。共通の述語は
`axiom Holds : Prop → Prop` とする。

```lean
-- Visible
public theorem shared (P : Prop) (h : Holds P) : Holds P := h

-- LocalProof
public theorem shared {Q : Prop} (q : Holds Q) : Holds Q := q
```

どちらも同じ命題を表す。束縛変数の番号に直せば、引数名の違いは消える。
ところが利用者に型を返すときは、丸括弧と波括弧の違いが必要になる。
前者は命題を明示的に渡し、後者は命題の推論を Lean に任せられる。

```mermaid
flowchart TD
  V["Visible を公開して読み込む"] --> P["公開用の型は (P : Prop)"]
  V --> I["内部用の候補を比較"]
  L["LocalProof を内部だけで読み込む"] --> I
  I -->|通常の import| A["公理として {Q : Prop} を返す"]
  I -->|import all| T["証明付きの定理として {Q : Prop} を返す"]
  P --> E["どちらの場合も公開用は公理"]
```

`record_module_origin` は選んだ型が検査済みの型と束縛名・暗黙指定を
除いて一致することを確かめ、複製を保持する。比較試験では Lean の
`Expr.equal` で表示名と暗黙指定まで照合する。こうして、統合できるかの
判定と、統合後にどの型を返すかの検証を別々に行える。

## 38. 自分の名前を使えるのはいつか

同じ `partial` でも、カーネルに渡す宣言の形式によって検査順が変わる。
例として `f : Nat := f` を考える。Ruby の [Environment](../lib/environment.rb)
で次の二つを別々の空の教材環境に渡してみよう。

```ruby
k = MiniLean::Prelude.new
n = k.const("Nat")
f = k.const("f")
# 一つずつ実行する。最初の呼び出しでは unknownConstant になる。
k.definition("f", n, f, safety: :partial)
k.mutual({ "f" => [n, f] }, safety: :partial)
```

```mermaid
flowchart TD
  A["f の型 Nat を検査"] --> B{"カーネルに渡す形式"}
  B -->|"単独の safe または partial"| C["旧環境で本体 f を検査"]
  C --> D["まだ f がないため拒否"]
  B -->|"単独の unsafe または相互定義"| E["全員の名前と型を仮登録"]
  E --> F["本体 f の型が Nat と分かる"]
  F --> G["全員が通れば登録を確定"]
  E --> H["一つでも失敗したら旧環境に戻す"]
```

相互定義に渡せるのは partial と unsafe だけで、メンバーは一つでもよい。
ここで検査したのは型であり、計算が終了する保証はない。

### unsafe 宣言を検査する側と使う側

すでに `T : Type := Nat` が unsafe で登録されているとする。
[公式版との比較](../tools/Safety.lean)では次の違いが出る。

| 登録する宣言 | 結果 | 理由 |
|---|---|---|
| unsafe 公理 a : T | 受理 | 公理の型を unsafe で検査する |
| unsafe 不透明宣言 b : T := 0 | 拒否 | 型の検査で T を参照できない |
| unsafe 不透明宣言 c : Type := T | 拒否 | 本体の検査でも T を参照できない |
| unsafe 不透明宣言 d : Type := Nat | 受理 | 型と本体の両方が safe で通る |

最後の d も登録後は unsafe になる。safe な定義から d を使うことはできない。

## 39. 帰納型の正値性と unsafe

木 T を作るために関数を一つ渡すとしよう。関数の型で T が矢印の
どちら側にあるかによって、再帰の意味が変わる。

| フィールドの型 | 関数の役割 | 通常の帰納型 |
|---|---|---|
| `Nat → T` | 番号を渡すと子の木を返す | 受理 |
| `T → Nat` | 木を受け取って数を返す | 拒否 |

後者では関数の入力に T が現れる。これを負の位置という。関数を取り出して
今作った木そのものを入力できるため、子へ進めば必ず小さくなるという
再帰の前提を保てない。[Ruby の検査](../lib/inductive.rb) では
`recursive_domain` が矢印の左辺を調べる。

```mermaid
flowchart TD
  A["フィールド T → Nat"] --> B{"型と宇宙の検査を通るか"}
  B -->|いいえ| E["拒否して元の環境に戻す"]
  B -->|はい| C{"unsafe 宣言か"}
  C -->|いいえ| D["入力に T が現れるため拒否"]
  D --> E
  C -->|はい| F["正値性の検査を省く"]
  F --> G{"コンストラクタの戻り値は正しいか"}
  G -->|いいえ| E
  G -->|はい| H["型・コンストラクタ・再帰子をまとめて unsafe として登録"]
```

[公式カーネルに渡す例](../tools/Safety.lean) と同じ宣言を Ruby で試せる。

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
t = k.const("T")
field = k.pi(t, k.const("Nat"))
family = { "T" => [k.sort(1), { "T.mk" => k.pi(field, t) }] }
k.inductive(family, unsafe: true)
k.definition("UseT", k.sort(1), t, safety: :unsafe) # 受理
k.definition("SafeT", k.sort(1), t)                # ここで例外
```

最後の行で型 T を参照するだけでも例外になる。コンストラクタと再帰子にも
同じ制限がかかる。[テスト](../test/safety_test.rb) は宣言に失敗した後で
同じ名前を使い直せることと、検査器が safe に戻ることも確認する。

## 40. フィールドを取り出せる条件

Ruby の Struct では、先頭の値は `x[0]` で読める。Lean の内部表現では
型の名前も指定する。たとえば `proj("ProbeIndexed", 0, x)` なら、
x の型が ProbeIndexed のどの添字を持つかを調べてから、0 番の型を返す。

[公式版で試す例](../tools/Diagnostics.lean) のコンストラクタは
`mk : (n : Nat) → ProbeIndexed (Nat.succ n)` である。
`mk 7` の型に現れる 8 は計算結果の添字で、保存したフィールドは 7 だ。
コンストラクタの型に代入する共通パラメータと添字を区別する必要がある。

```mermaid
flowchart TD
  X["x = mk 7"] --> T["x の型は ProbeIndexed 8"]
  T --> A["型の引数は添字 1 個、共通パラメータ 0 個"]
  A --> F["コンストラクタの先頭の引数の型は Nat"]
  X --> V["射影を簡約すると 7"]
```

[再帰子の実装](../lib/recursor.rb) は、コンストラクタが一つの型に対して
射影用の情報を `@projections` に保存する。構造体の η 規則に使う
`@records` は別に管理する。たとえば再帰型 `ProbeLoop` では
`(mk x).next` を x に簡約できる。一方、変数 y に対して
`mk y.next` と y が定義的に等しいとはいえない。

### 証明の中のデータを隠す

Prop に属する型の証明から、次の二つのフィールドのうち h を取り出したい。

| 最初のフィールド | 次のフィールド | h の射影 |
|---|---|---|
| `n : Nat` | `h : 0 = 0` | 受理 |
| `n : Nat` | `h : n = n` | 拒否 |

後者で h の型を作るには、証明 p に対して `p.n = p.n` と書く必要がある。
ここで p.n は証明から自然数を取り出す禁止された射影になる。
前者では n を一度も使わずに h の型を決められる。
[回帰テスト](../test/diagnostic_test.rb) は両方の判定を確かめる。

## 41. 置換するとき、どこまで木をたどるか

ラムダ式 `fun x => x` の中には変数が一つある。この x の意味は式の中で
決まるので、式の外にある変数を置き換えても変わらない。対して
`fun x => f x` の f が外側で束縛されていれば、置換が必要になる。

[TermIndex](../lib/term_index.rb) は部分式ごとに、意味を決めるのに
必要な外側の束縛の数を記録する。変数の番号は 0 から始まるため、
`var(i)` には i + 1 個必要になる。

```mermaid
flowchart BT
  F["var(1) は f を指す。必要数 2"] --> A["適用 f x は大きい方を採用して 2"]
  X["var(0) は x を指す。必要数 1"] --> A
  A --> L["λ が本体に 1 個供給するので、残りは 1"]
  N["引数の型 Nat の必要数は 0"] --> L
```

| 項 | 外側の束縛が必要な数 | 理由 |
|---|---:|---|
| `lam(n, var(0))` | 0 | n を Nat とすると、本体の変数はこの λ で決まる |
| `lam(var(0), var(0))` | 1 | 引数の型は λ の外側にある |
| `bind(n, var(0), var(0))` | 1 | let の右辺は新しい変数をまだ使えない |

[置換処理](../lib/terms.rb) は、すでに通過した束縛の数で足りるとき、
その部分式をそのまま返す。未計測の項は通常どおりたどる。子が一つも
変わらなければ親の配列も再利用する。同じ深さで置換先が何度も現れたら、
番号を調整した引数を一度だけ作る。

共有した項は変更しない。配列を直接書き換えると、同じ部分式を使う別の
証明まで変わってしまう。[テスト](../test/sharing_test.rb) では、
内容の一致を assert_equal で、同じ配列の再利用を assert_same で検査する。

### モジュール全体を検査するときのメモリ

上の工夫は一つの項に対するものだ。数万件の宣言を読み込む場合は、
検査を待つ証明の置き場所も問題になる。[ModuleNodes](../tools/module_nodes.rb)
は最初に JSON を一行ずつ読み、各宣言の式の表をファイル上の位置に置き換える。

```mermaid
flowchart LR
  J["宣言ごとに 1 行の JSON"] --> M["名前・依存先・行の位置と長さ・ダイジェスト"]
  M --> D["依存先から順に宣言を選ぶ"]
  D --> R["必要な行だけ読み直す"]
  R --> Q{"最初に読んだ行と同じか"}
  Q -->|はい| T["式の表から型と本体を復元して検査"]
  Q -->|いいえ| E["変更された入力を拒否"]
```

この方法ではファイルを二度読む。日本語の名前や Windows の改行があっても
位置がずれないよう、長さはバイト単位で数える。読み直した行の SHA-256 は
入力の変更を検出するために使う。証明が正しいかは毎回カーネルが検査する。

## 42. 空の環境で 7 の型を調べる

Ruby で `MiniLean::Checker.new` を作ると、まだ Nat も String も
宣言されていない。ここで数値 7 の型を尋ねると Nat が返る。
続けて、その Nat 自体の型を尋ねると例外になる。

```ruby
require_relative "lib/checker"
k = MiniLean::Checker.new
t = k.infer(k.nat(7)) # ["const", "Nat", []]
k.infer(t)            # unknownConstant
```

```mermaid
flowchart TD
  I["infer に入力"] --> L["リテラル 7"]
  I --> C["定数 Nat"]
  L --> S["大きさの上限を検査"]
  S --> N["Nat という型を表す項を返す"]
  C --> E{"環境に Nat の宣言があるか"}
  E -->|ある| T["宣言された型を返す"]
  E -->|ない| X["unknownConstant"]
```

文字列リテラルと定数 String にも同じ違いがある。型名を返すだけでは
宣言は追加されない。[公式版](../tools/Diagnostics.lean) と
[Ruby 版](../tools/diagnostic_probe.rb) の BARE という出力で4件を照合できる。

## 43. 証明を比較するときに計算を省ける理由

同じ命題の証明は、作り方が違っても定義的に等しい。これを proof irrelevance
という。[比較テスト](../tools/NatSize.lean) では、自然数の再帰で作った
証明 p と、反射律を使った証明を比べる。

* p の初期値は `0 = 0` の証明とし、各ステップでは前の証明をそのまま返す。
* 再帰の回数は `Nat.pow 2 3` と書く。何回繰り返しても命題は `0 = 0` だ。
* 比較相手は `Eq.refl 0` と `Eq.refl 1` の二つを用意する。

```mermaid
flowchart TD
  P["p と比較相手の型を調べる"] --> Q{"p の型は命題か"}
  Q -->|はい| C["命題どうしを比較する"]
  C --> A["0 = 0 と 0 = 0 なら true"]
  C --> B["0 = 0 と 1 = 1 なら false"]
  Q -->|いいえ| D["通常の簡約と比較を続ける"]
```

ここで `1 = 1` も証明できるが、`0 = 0` とは違う命題だ。
[compare_proofs](../lib/reduction.rb) は二つの命題を `Subcomparison` に入れて返し、
比較ループが命題の不一致を確認して `false` と判定する。
左辺が証明でない場合は `nil` を返し、通常の比較を続ける。

テストでは自然数のサイズ上限を小さくする。答えの 8 自体は小さいが、
べき乗の計算前に使うサイズの見積もりが上限を超える。
証明を先に簡約すると、この不要な計算で例外になる。命題を先に比べれば
回数を計算せずに両方の結果が決まる。証明の型検査は比較前に行っている。

### 命題が別の証明を引数に取るとき

次の例では `ha` と `hb` の型はそれぞれ `Q a` と `Q b` です。
`Q` は証明を引数に取って命題を返す関数です。

```lean
example (P : Prop) (a b : P) (Q : P → Prop) (ha : Q a) (hb : Q b) :
    ha = hb := rfl
```

```mermaid
flowchart TD
  A["証明 ha と hb を比較"] --> B["命題 Q a と Q b を比較"]
  B --> C["関数 Q が共通なので引数 a と b を比較"]
  C --> D["a と b の型はどちらも P"]
  D --> E["同じ命題の証明なので a と b は一致"]
  E --> F["Q a と Q b が一致し、ha と hb も一致"]
```

この関係を繰り返すと、証明を比較するたびに次の命題の比較が必要になります。
Ruby では [compare_terms](../lib/reduction.rb) の `pending` 配列に、判定を待つ組を積みます。
命題の一致が分かったら、配列から逆順に取り出して成功を記録します。
Ruby の呼び出しを増やさずに、カーネルの深さは一段ずつ数えます。

[比較試験](../tools/Regular.lean) では、左の証明を公理として宣言し、
右の証明を直前の証明に関数を適用して作ります。
`ruby tools/regular_probe.rb` の `PROOFCHAIN` 行で、推論した型と左右両向きの
比較結果、定理の登録結果を確認できます。1,024 段では再帰上限 64 で深さ超過になります。
65 に上げると、最終段の命題は受理され、初段の命題 `ChainP` にすり替えた宣言は
型不一致で拒否されます。この数値はこの試験の宣言に対する測定結果です。

## 44. 不透明な定義の中身を調べる

Ruby のコードを読むとき、メソッドの実装を調べる操作と、メソッドを実行する
操作は別々に行える。Lean の環境でも、宣言の内容を調べる操作と、
式の比較中に定義を展開する操作には別の入口がある。

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
key = k.declare("answer", k.const("Nat"), k.nat(42), opaque: true)
k.constant_info("answer").kind                        # :opaque
k.constant_info("answer").value                       # nil
k.constant_info("answer", include_opaque: true).value # ["nat", 42]
k.whnf(key)                                           # ["const", "answer", []]
```

```mermaid
flowchart TD
  A["型と本体を検査"] --> B{"宣言の種類"}
  B -->|通常の定義| D["展開用の本体を保存"]
  B -->|不透明宣言| H["照会専用の本体を保存"]
  B -->|定理| T["証明を保存"]
  T --> W
  T -->|通常の照会| N
  T -->|include_opaque が true| I
  D --> W["whnf で展開できる"]
  D --> I["constant_info で複製を返す"]
  H -->|include_opaque が true| I
  H -->|通常の照会| N["型は返すが value は nil"]
```

[constant_info](../lib/environment.rb) は宣言時の宇宙変数を残したまま、
名前、種別、宇宙引数、型、本体、安全性区分を返す。取得した配列を書き換えても
検査済みの式が変わらないように、共有関係を保って複製する。
たとえば同じ部分証明への参照が二つあれば、複製後も一つの配列を共有する。

[比較スクリプト](../tools/info_probe.rb) は公式の ConstantInfo.value? を
通常の設定と true の両方で呼び出した結果と照合する。公理には最初から本体が
ないので、どちらの設定でも nil となる。

## 45. 帰納型の宣言から再帰子を読む

リストを調べると、型・コンストラクタ・再帰子が別々に登録されている。
それぞれの宣言に固有の情報を `details` で取得できる。

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
k.constant_info("List").details[:constructors] # ["List.nil", "List.cons"]
k.constant_info("List.cons").details[:fields]  # 2
k.constant_info("List.rec").details[:minors]   # 2
```

二つの 2 は意味が違う。fields は cons に渡す先頭要素と残りのリストを数える。
minors は再帰子に渡す nil 用と cons 用の分岐を数える。

```mermaid
flowchart TD
  L["List α"] --> N["nil のフィールドは 0 個"]
  L --> C["cons のフィールドは 2 個"]
  N --> B["空リスト用の分岐"]
  C --> S["先頭・残り・残りの再帰結果を使う分岐"]
  B --> R["List.rec の分岐は合計 2 個"]
  S --> R
```

相互宣言では `all` に型名が宣言順で並ぶ。各型に対して再帰の結果の型を
指定する引数が必要になる。その個数が `motives` である。たとえば
[LeftBox と RightBox](../tools/ConstantInfo.lean) にはそれぞれ一つの
コンストラクタがある。どちらの再帰子も motives と minors がともに 2 になる。

### 相互宣言と再帰の関係

LeftBox は自然数を一つ持ち、RightBox は空である。互いを参照しないため
両方の `recursive` は false になる。LeftBox の値を分解して作り直すと
元の値と定義的に等しく、RightBox の任意の二つの値も定義的に等しい。
一方、グループ内の一つでも再帰的なら、この二つの規則は使えない。

[実装](../lib/inductive.rb) の recursion_flags はフィールドの型を調べる。
List の末尾のように同じ型を直接持つ場合と、Fan のように
`Nat → Fan` で子を返す場合はともに recursive が true になる。
後者では関数の型に再帰が現れるので、さらに reflexive が true になる。

## 46. 再帰子の計算規則を実行する

リストの長さを数えるとき、空なら 0、先頭と残りがあれば残りの長さに
1 を足す。この二つの分岐をどのように呼ぶかは、List の宣言から生成できる。
[rule_body](../lib/recursor.rb) はコンストラクタごとに右辺を λ 式として作る。

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
rules = k.constant_info("List.rec").details.fetch(:rules)
rules.map { |r| [r[:constructor], r[:fields]] }
# => [["List.nil", 0], ["List.cons", 2]]
pp rules.last.fetch(:rhs)
```

型引数を α、結果の型を決める関数を C、空の場合を z、先頭がある場合を
s と書く。cons 用の右辺は、束縛変数に読みやすい名前を付けると
`fun α C z s x xs => s x xs (List.rec α C z s xs)` になる。

```mermaid
flowchart TD
  A["List.rec でリストの長さを計算"] --> B{"対象のコンストラクタ"}
  B -->|nil| Z["z を返す"]
  B -->|cons| F["フィールド x と xs を取り出す"]
  F --> R["同じ再帰子を xs に適用する項を作る"]
  R --> S["s に x、xs、再帰の項を渡す"]
  S --> L["長さの場合は再帰結果に 1 を足す"]
```

再帰の項を作った時点では、まだ残りのリストを計算する必要はない。
分岐がその引数を使ったときに簡約が進む。
[実行例](../test/diagnostic_test.rb) は要素が一つのリストに対し、規則の
右辺を直接適用した結果と、再帰子から得た結果がどちらも 1 になることを調べる。
[公式版との比較](../tools/info_probe.rb) では宇宙引数をすべて 1 にそろえ、
8 規則のコンストラクタ名、フィールド数、右辺の式の木を照合する。

## 47. 型の注釈はどこで消えるか

Lean の加算には、左辺、右辺、結果の型を別々に指定できる HAdd という
クラスがある。結果の型には `outParam` が付く。これはインスタンスを探す際に、
入力から結果の型を決められると伝える注釈だ。

HAdd の再帰子を生成するときは、引数を一つずつ局所変数に置き換える。
[telescope](../lib/binders.rb) はこの時点で引数の型の外側にある注釈を外す。
宣言に記録された元の型はそのまま残る。

```mermaid
flowchart TD
  A["引数の型を読む"] --> B{"外側は引数注釈か"}
  B -->|"outParam または semiOutParam"| C["唯一の引数を取り出す"]
  B -->|"optParam または autoParam"| D["二つの引数のうち型だけを取り出す"]
  C --> B
  D --> B
  B -->|それ以外| E["この型で局所変数を作る"]
  E --> F["再帰子の型と計算規則を生成"]
```

たとえば `outParam (optParam Nat 0)` なら Nat まで進む。
`Nat → outParam Nat` は外側が関数型なので、そこで止まる。
引数が足りない `optParam Nat` もそのままにする。

この違いは型が定義的に等しいかを調べるだけでは見逃しやすい。
そこで[モジュールの検査](../tools/module_replay.rb)では、再帰子の型を調べた後、
公式から取り出した規則と Ruby が生成した規則の式の木も比較する。
宇宙変数は宣言順に対応させ、変数の具体的な名前の違いを吸収する。
第46章の8規則の比較と異なり、宇宙変数は数値に置き換えずに残す。

## 48. 帰納型の宣言ではどこを簡約するか

恒等関数を `id` と書く。たとえば `id Type` は一度簡約すると Type になる。
では、帰納型の宣言で `Nat → Type` を `Nat → id Type` に変えてもよいだろうか。

[公式版に直接渡すテスト](../tools/Parameters.lean) では、
最初の Nat を全コンストラクタに共通するパラメータとする場合と、
値ごとに変わる添字とする場合を比べている。

| 帰納型の型 | Nat は添字 | Nat は共通パラメータ |
|---|---|---|
| `Nat → id Type` | 受理 | 受理 |
| `id (Nat → Type)` | 受理 | 拒否 |

共通パラメータを一つ指定した場合、外側に引数の束縛が一つ必要になる。
二行目では外側が関数適用なので、その段階では束縛が見つからない。

```mermaid
flowchart TD
  A["元の型を検査"] --> B["指定個数の共通パラメータを開く"]
  B -->|不足| X["拒否"]
  B -->|完了| C["残りの型を弱頭簡約"]
  C --> D{"先頭の形は何か"}
  D -->|Π| I["添字を一つ開く"]
  I --> C
  D -->|Sort| S["結果の宇宙を記録"]
  D -->|その他| X
```

[family_indices](../lib/inductive.rb) は telescope にブロックを渡して、
添字を一つ開くたびに弱頭簡約を行う。コンストラクタの戻り値の検査は別で、
`Wrapped n` を `id (Wrapped n)` で包んだ例はどちらの設定でも拒否される。

## 49. 簡約で消える引数を先に検査する

共通パラメータ α を持つ帰納型 `Hidden α` を考える。
コンストラクタのフィールドの型に、引数を捨てて Nat を返す関数を使う。
次の三つの型はすべて Nat に簡約されるが、宣言の検査結果は異なる。

| フィールドの型 | 判定 | 理由 |
|---|---|---|
| `(fun _ => Nat) (Hidden α)` | 受理 | 宣言した α をそのまま使っている |
| `(fun _ => Nat) (Hidden Nat)` | 拒否 | α を固定の型に変えた |
| `(fun _ => Nat) (Hidden (id α))` | 拒否 | 引数が変数そのものではない |

```mermaid
flowchart TD
  A["元のコンストラクタ型"] --> B["宣言中の型が現れる場所を探す"]
  B --> C{"宇宙引数と共通パラメータが宣言どおりか"}
  C -->|いいえ| D["簡約する前に拒否"]
  C -->|はい| E["添字の中も検査"]
  E --> F["全出現の確認後に入れ子の展開と型検査へ進む"]
```

[check_uniform_occurrences](../lib/inductive.rb) は、式とその場所の束縛の深さを
組にして調べる。α だけを束縛した位置なら α は `var(0)` だが、
その内側で変数を一つ束縛すると `var(1)` になる。同じ部分式が共有されていても、
深さが違えば改めて検査する。[公式版との比較](../tools/Parameters.lean) では
上の三つを safe と unsafe の両方で試している。

## 50. 入れ子の補助型に持ち出せる変数

自然数を添字に取る型 `BranchAt : Nat → Type` を考えよう。
コンストラクタが最初に n を受け取り、次に子のリストを受け取って
`BranchAt n` を作る。子の型を変えると次の違いが出る。

| 子のリスト | 判定 | 補助型を作る時点で分かること |
|---|---|---|
| `List (BranchAt 0)` | 受理 | 添字は常に 0 |
| `List (BranchAt n)` | 拒否 | n は個々のコンストラクタが受け取る |

```mermaid
flowchart TD
  A["親の共通パラメータを開く"] --> B["入れ子の List を見つける"]
  B --> C{"List の型引数がコンストラクタの変数を参照するか"}
  C -->|はい| D["補助型を作る前に拒否"]
  C -->|いいえ| E["要素の型を固定して List の分岐を展開"]
```

[add_container_group](../lib/nested.rb) が調べる時点で、親の共通パラメータは
すでに local に置き換わっている。ここで型引数の外側を指す var が残っていれば、
補助型の宣言ではその変数を解決できない。型引数の内側の λ が束縛する変数は使える。

### 内部名と利用者の名前を分ける

公式版は補助型を作るために `_nested` という名前空間を予約する。
帰納型の宣言で `_nested.X` を参照すると拒否される。
一方、`_nestedX` と `Outer._nested.X` は先頭の名前が異なるため使える。
[宣言前の検査](../lib/diagnostics.rb) は定数の名前と射影が指定する型名の両方を見る。
[比較例](../tools/Parameters.lean) では、あらかじめ同名の公理を登録して、
単に名前が見つからないために拒否された可能性を除いている。

## 51. 同じ環境から二つの定義を試す

Lean では宣言を追加すると新しい環境が返る。元の環境を残しておけば、
同じ名前に別の定義を与えた場合の違いを調べられる。
[Ruby 版](../lib/environment.rb) では次のように書ける。

```ruby
require_relative "lib/prelude"
base = MiniLean::Prelude.new
n = base.const("Nat")
left  = base.extend_environment { |k| k.definition("x", n, k.nat(1)) }
right = base.extend_environment { |k| k.definition("x", n, k.nat(2)) }
left.whnf(base.const("x"))  # ["nat", 1]
right.whnf(base.const("x")) # ["nat", 2]
```

```mermaid
flowchart TD
  B["base には Nat があり x はない"] --> L["left は x を 1 と定義"]
  B --> R["right は x を 2 と定義"]
  L --> E["left に x を再登録すると重複エラー"]
  B --> N["base からは新たに x を定義できる"]
```

ブロックに渡す検査器には、宣言を管理する表を複製して渡す。ブロックの途中で
型エラーになっても、元の表には書き込まれない。変更前からある式の配列は
共有するため、直接書き換えず、編集用の複製は constant_info から取得する。
局所変数と一時的な比較結果は各検査に固有なので引き継がない。

### 検査中だけ使う番号

[TermIndex](../lib/term_index.rb) には、配列の実体から番号を引く表と、
式の形から番号を引く表がある。前者に Ruby の ObjectSpace::WeakMap を使うと、
ほかから参照されなくなった一時的な配列を検査中にも回収できる。
同じ式を後で組み立て直しても、後者から同じ番号が得られる。
子の番号と項に書かれた整数を取り違えないよう、整数には literal という印を付ける。

## 52. 型検査で展開した定義を数える

型の別名を二段重ねた場合、検査器はどこまで本体を読むのだろう。
次の例では Outer という型を期待している場所に、型が Nat の数値を渡す。

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
k.definition("Alias", k.sort(1), k.const("Nat"))
k.definition("Outer", k.sort(1), k.const("Alias"))
k.enable_diagnostics
k.definition("example", k.const("Outer"), k.nat(0))
p k.unfold_counts # {"Outer"=>1, "Alias"=>1}
```

```mermaid
flowchart TD
  A["0 の型 Nat と Outer を比較"] --> B["Outer を展開して Alias を得る"]
  B --> C["Alias を展開して Nat を得る"]
  C --> D{"宣言全体の検査が成功したか"}
  D -->|はい| E["両方の回数を環境に反映"]
  D -->|いいえ| F["今回の回数を破棄"]
```

[UnfoldDiagnostics](../lib/diagnostics.rb) は宣言を追加する間だけ記録する。
直接 whnf を呼んでも回数は増えない。再帰子や商型の計算規則が適用された
ときも、その名前を記録する。単に定数の型を調べるだけでは増えない。

* `enable_diagnostics(false)` はこれまでの回数を残して記録を止める。
* `reset_diagnostics` は記録の有効・無効を保ち、回数だけを消す。

[公式版との比較](../tools/Diagnostics.lean) では元の環境と分岐後の環境を
合わせて6通り調べる。展開の順番やキャッシュの使い方が違えば、同じ宣言を
受理しても回数に差が出ることがある。

## 53. 宣言はどのモジュールから来たか

Lean の環境は読み込んだモジュール名を順番に並べ、各宣言の出所を
その配列の添字で表す。Ruby では `module_index_for` で番号を、
`module_name_for` で名前を取得できる。番号 0 は最初のモジュールを表す。
どの読み込み元にもない名前には nil が返る。コード生成用の補助名については第64節で扱う。

たとえば A と B が同名の定理を含み、今回検査したいライブラリが B だけに
依存しているとする。検査用の Lean 環境が A も先に読み込んでいると、
環境が答える出所は A になる。B の証明は引き続き検査する必要がある。

```mermaid
flowchart TD
  H["公式環境のモジュール一覧"] --> A["先に読み込んだ A に定理 t がある"]
  H --> B["対象の依存先 B にも t がある"]
  A --> I["最初に現れるモジュール番号を選ぶ"]
  B --> I
  B --> C["B の証明を Ruby で検査"]
  I --> D["公式の getModuleIdxFor? と比較"]
  C -->|成功| R["環境の t に出所を記録"]
  D -->|一致| R
```

[書き出し処理](../tools/Module.lean) は対象外のモジュールから同名の宣言の
所在だけを取り出す。[再検査処理](../tools/module_replay.rb) はこの情報を
出所の照合に使う。対象外の証明を検査済みとして持ち込むことはない。
検査に失敗した宣言の名前を後で使い直しても、以前の出所は付かない。

## 54. 複数の引数を一度に代入する

`(fun x y => fun z => f x y z) a b` を簡約すると、
`fun z => f a b z` になる。x と y を一つずつ置き換えると、
同じ本体を二度たどる。[substitute_many](../lib/terms.rb) は一回の走査で
両方を置き換える。引数は左から a、b の順に並び、本体に近い y が b に対応する。

```mermaid
flowchart TD
  V["変数番号 i から残った束縛の深さを引く"] --> Q{"差はいくつか"}
  Q -->|負| Z["内側の z なのでそのまま"]
  Q -->|0| Y["y を b に置換"]
  Q -->|1| X["x を a に置換"]
  Q -->|"2 以上"| F["外側の変数なので番号を 2 減らす"]
```

引数 a や b 自体に外側の変数が含まれるときは、残った z に捕まらないように
番号を一つ増やす。同じ引数が同じ深さで再び必要になった場合は、
すでに番号を調整した式を使える。

### 途中で代入が必要になる場合

恒等関数 `id : (α : Type) → α → α` に、まず型 `Nat → Nat`、
次に関数 `fun n => n`、最後に数値 4 を渡す。
型の式をそのままたどると、二つ目の引数の後には α しか見えない。
ここで最初の二つの引数を代入すると α が `Nat → Nat` になり、三つ目の引数を
受け取れることが分かる。[型推論](../lib/reduction.rb) の known_type_core は
この手順を検査済みの式に使う。未検査の式では各引数の型も確かめる。

[テスト](../test/sharing_test.rb) では、この例の結果が 4 になることに加え、
外側の変数を含む引数を一つから五つまで与え、一つずつ代入した結果と照合する。

## 55. 引数を左から検査し、関数型を右から組み立てる

例は `fun (α : Type) (x : α) => x`。Ruby の配列では
`lam(sort(1), lam(var(0), var(0)))` と書く。二つの `var(0)` が
指す相手は違う。番号はその時点で最も近い引数から数える。

```mermaid
flowchart TD
  A["空の文脈で Type を検査"] --> B["α を追加。var(0) は α"]
  B --> C["x の型 α を検査"]
  C --> D["x を追加。var(0) は x、var(1) は α"]
  D --> E["本体 x の型は α なので var(1)"]
  E --> F["内側を閉じる。pi(var(0), var(1))"]
  F --> G["外側を閉じる。Π (α : Type), α → α"]
```

[infer_chain](../lib/checker.rb) は同じ形式の束縛が続く間、
引数の型を調べてから文脈の先頭に追加する。λ の場合は引数の型を
`BinderGroup` の `parts` に束縛ごと保存し、本体の型を求めた後で逆順に取り出す。
Π 自体の型を求める場合は宇宙レベルを保存する。上の例では
内側が `imax 1 1 = 1`、外側が `imax 2 1 = 2` なので全体は `Sort 2` に属する。

[比較試験](../tools/Limits.lean) では Nat の引数を 512 個並べ、
最初の引数を返す。本体は `var(511)` になる。再帰上限 1 でも受理される。
すべての引数が同じ型なので、型検査だけでは最後の引数を返す間違いに
気づけない。[Ruby のテスト](../test/resource_test.rb) では
`var(0)` を返す関数と定義的に等しくないことも確認する。

## 56. 共有した式を二つ作って比べる

Ruby で `t = app(f, t, t)` と書くと、二つの引数は同じ配列を指す。
同じ手順をもう一度実行して作った式とは、配列の実体が異なる。

```mermaid
flowchart LR
  A["左の f t t"] -->|第1引数| B["左の t = f 0 0"]
  A -->|第2引数| B
  C["右の f t t"] -->|第1引数| D["右の t = f 0 0"]
  C -->|第2引数| D
  B --> E["同じ構造番号"]
  D --> E
```

引数ごとに配列の中身を比較すると、深さ 60 で葉の出現回数は 2 の 60 乗になる。
[TermIndex](../lib/term_index.rb) は子から順に番号を付け、同じ配列を
再訪したら番号を再利用する。別の配列にも子の番号とタグが一致すれば
同じ番号を割り当てる。番号を比較できるのは同じ索引の中だけだ。

配列の構造を厳密に比べるのが `same_syntax?` だ。定義的等価性の入口ではさらに、
入れ子の束縛名や暗黙指定を無視する [alpha_equal?](../lib/comparison_cache.rb) を使う。
これが真なら比較はそこで終わる。
偽の場合も、たとえば `(fun x => x) 0` と `0` は簡約で一致するため、
[定義的等価性の判定](../lib/reduction.rb) を続ける。
[回帰テスト](../test/sharing_test.rb) では葉を 1 に替えた式にも別の番号が付くことを調べる。

## 57. 入れ子のどこで引数の型が違ったか

`Nat.succ (Nat.succ Nat)` を考える。内側の引数は自然数の値ではなく、
型そのものだ。外側の呼び出しを検査する途中でも、例外には内側の式を残す。

```mermaid
flowchart TD
  A["外側の適用"] --> B["内側の適用 Nat.succ Nat"]
  B --> C["関数 Nat.succ の型は Nat → Nat"]
  B --> D["引数 Nat の型は Sort 1"]
  C --> E["期待する Nat と実際の Sort 1 を比較"]
  D --> E
  E --> F["appTypeMismatch に内側の適用と両方の型を保存"]
```

[infer_chain](../lib/checker.rb) は検査を待つ各段に関数の型と適用式を
保存する。失敗したら `MiniLean::Error#details` の次のキーを読む。

| 公式の例外 | Ruby で取り出せる情報 |
| --- | --- |
| funExpected | `application` は適用全体、`term` は関数の位置にあった式 |
| appTypeMismatch | `application` は適用全体、`fun_type` は関数の型、`actual` は引数の型 |
| invalidProj | `projection` は射影全体、`term` は射影の対象 |

[比較試験](../tools/diagnostic_probe.rb) は `ruby tools/diagnostic_probe.rb` で実行できる。
三つの DETAIL 行は [Lean 側](../tools/Diagnostics.lean) と Ruby 側が
それぞれ例外から該当する式を取り出して期待値と比較した結果を示す。

## 58. eagerReduce が変えるのは計算の順序

自然数を受け取って常に 2 を返す関数を `EagerTwo` とする。
変数 x の値が分からなくても、`Nat.mul (EagerTwo x) 3` は 6 になる。
では、この式を含む命題の証明を、6 を使って書いた命題の証明として渡すとき、
カーネルはいつ掛け算を計算するだろうか。

```mermaid
flowchart TD
  A["引数の型 P (Nat.mul (EagerTwo x) 3) と P 6 を比較"] --> B{"引数は eagerReduce α h ?"}
  B -->|通常の h| C["x が残るので Nat.mul の定義を展開"]
  B -->|はい| D["EagerTwo x を先に 2 へ簡約"]
  C --> E["計算結果は 6"]
  D --> F["数値演算で 2 × 3 を計算"]
  F --> E
  E --> G["比較を終えて元の設定に戻す"]
```

`eagerReduce` 自身は受け取った値をそのまま返す関数だ。
[argument_matches?](../lib/checker.rb) は型と値の二引数がそろった形を検出し、
比較中だけ先に計算することを許す。例外が出ても Ruby の `ensure` が設定を戻す。
この設定は [自然数演算](../lib/delta.rb) と
[右辺が Bool.true の比較](../lib/reduction.rb) で参照する。

[TermIndex](../lib/term_index.rb) は式の外の変数を参照するか記録する。
`lam(n, var(0))` の変数はこの λ に束縛されているので、式全体は閉じている。
一方、λ の本体だけを比較するときの `var(0)` は外の変数を指す。

`ruby tools/diagnostic_probe.rb` は公式の掛け算の定義を読み込み、
通常、指定あり、再び通常の順に同じ比較を行う。EAGER 行の末尾は
`Nat.mul` の展開回数で、公式版も Ruby 版も 1、0、1 となる。

## 59. 掛け算を始める前に、両辺を見比べる

構造体に関数 f を入れ、射影で取り出して使う。引数が違って見えても、
右の恒等関数を一度簡約すれば両辺が一致する。

```mermaid
flowchart TD
  A["box.f 0 と box.f ((fun x => x) 0)"] --> B["両側の射影を一段だけ簡約"]
  B --> C["同じ定義 f が現れる"]
  C --> D["引数 0 と (fun x => x) 0 を比較"]
  D --> E["0 と 0 が一致。f の本体は不要"]
  C -.-> F["引数が一致しない場合は f の展開を試す"]
```

[回帰テスト](../test/diagnostic_test.rb) は f の本体に、設定した数値サイズ上限を
超える累乗を置く。左辺だけを弱頭正規形にすると例外になるが、両辺の比較は成功する。
引数が違っても f が定数関数なら結果は同じなので、引数の不一致だけでは
両辺が違うと断定できない。

この順序が効いた実例が、公式ライブラリの `Nat.trailingZeros_rec_eq_bits` の
補助証明だった。以前の実装では左右の減算を別々に計算しようとして、
途中で `Nat.ble (2^64) x` の再帰定義に入った。変数 x は値が分からず、
巨大な左引数を一つずつ減らして Ruby のスタックを使い切った。
[lazy_delta](../lib/delta.rb) が射影の直後に比較し直すことで、この計算を省ける。

### 数値演算と再帰定義を区別する

[数値演算](../lib/primitives.rb) はまず左引数を調べる。数値にならなければ、
右引数を調べずに通常の定義へ戻る。そこから右引数が必要になるかは定義次第だ。
[公式比較](../tools/NatSize.lean) は未確定の左引数と、計算すると上限に
触れる右引数を使う。SHORT 行の true は弱頭簡約が例外なく終了したことを示す。

| 演算 | 8 バイトと 16 バイトでの結果 |
| --- | --- |
| Nat.beq、Nat.ble、Nat.mod | true |
| Nat.add、Nat.mul、Nat.sub、Nat.div、Nat.pow | false |

両側が `Nat.succ` のときも、先に中身を比較できる。PRED 行はこの規則で
同じ累乗の計算を省けたことを確かめる。

## 60. 構造体の同じフィールドを比べる

前節では構造体から関数を取り出して適用した。今度は関数が構造体を返す。
`(delayedBox 0).val` と `(delayedBox ((fun x => x) 0)).val` を比べよう。
どちらも同じ引数から作った箱なので、中身を計算しなくても結果は等しい。

```mermaid
flowchart TD
  A["x.i と y.i を比較"] --> B["x と y の定義を必要な分だけ展開"]
  B --> C{"同じ関数に等しい引数を渡している？"}
  C -->|はい| D["同じフィールドなので等しい"]
  C -->|未確定| E{"両側のコンストラクタが見える？"}
  E -->|はい| F["i 番目の値だけを比較"]
  E -->|いいえ| G["構造体の式同士を比較"]
  G -->|一致| D
  G -->|未確定| H["個々の射影を簡約して比較を続ける"]
```

[matching_projections?](../lib/delta.rb) は構造体名とフィールド番号が一致するときに使う。
たとえば `(大きな計算, 1)` と `(0, 1)` では、二番目の値だけを比較すればよい。
[constructor_field](../lib/recursor.rb) は引数列の先頭にある型パラメータを
飛ばして目的の値を取り出す。[テスト](../test/diagnostic_test.rb) では
二番目だけを 2 に変えると不一致になることも確かめる。

[公式比較](../tools/NatSize.lean) の delayedBox は、箱を作るときに
`Nat.pow 2 3` を再帰の回数として使う。8 バイトと 16 バイトの上限では
累乗の計算前にサイズの見積もりが上限を超える。`PROJ true false` の
最初の値は両辺が等しいこと、次の値は左辺単独の弱頭簡約が失敗したことを表す。

## 61. 型検査で拒否する射影を簡約するとどうなるか

Ruby で `proj("List", 0, xs)` を作ってみよう。xs は `List.cons Nat 0 []` とする。
配列を作るだけなら自由だが、これを宣言の中で使えるかどうかは型検査が決める。

```mermaid
flowchart TD
  A["List の第 0 フィールドを要求"] --> B["infer で型検査"]
  A --> C["whnf で簡約だけを実行"]
  B --> D["List には nil と cons がある"]
  D --> E["invalidProj で拒否"]
  C --> F["List.cons の所属は List"]
  F --> G["型パラメータ Nat を飛ばす"]
  G --> H["先頭の要素 0 が得られる"]
```

簡約が進んでも、式が正しいことの証明にはならない。
[projected_field_type と constructor_field](../lib/recursor.rb) を読み比べると、
前者は型の定義を、後者は目の前のコンストラクタの引数を調べることが分かる。
構造体名が違う場合や番号が範囲外の場合は元の射影が残る。
[比較試験](../tools/Diagnostics.lean) の FIELD 行には型検査の結果と、
簡約結果が元の式、リスト、数値 0 のどれに一致したかを順に表示する。

### 文字列の第 1 フィールドは証明

文字列の第 0 フィールドにはバイト列が、第 1 フィールドにはそのバイト列が
正しい UTF-8 であることの証明が入る。`"茶🍵"` の場合を追ってみよう。

```mermaid
flowchart TD
  A["茶🍵"] --> B["chars = Char.ofNat 33590 と Char.ofNat 127861 のリスト"]
  B --> C["bytes = List.utf8Encode chars"]
  C --> D["rfl ByteArray bytes"]
  B --> E["ByteArray.IsValidUTF8.intro bytes chars 証明"]
  C --> E
  D --> E
```

[expand_string](../lib/strings.rb) は文字のリストを作り、環境の `String.ofList` に渡す。
公式環境では第 1 フィールドの補助定理を展開すると、上図の証明が現れる。
同じ命題の証明は定義的等価性の判定で区別できないので、
[比較試験](../tools/utf8_probe.rb) では型を検査した後、配列の構造も比較する。
教材の Prelude と公式モジュールを再構築した環境の両方で実行する。

## 62. 単独の式を調べる場合と宣言を登録する場合

宇宙パラメータ u を含む `Sort u` を例にする。式単体の型は `Sort (u+1)` と
分かる。一方で宣言に残すなら、u がその宣言のパラメータだと明示する必要がある。

```ruby
k = MiniLean::Prelude.new
t = k.sort(:u)
k.kernel_check(t)                     # ["sort", [:succ, :u]]
k.polymorphic("BoxType", [:u], t)     # u をパラメータとして登録
k.declare("OpenType", t)              # MiniLean::Error（u が未宣言）
```

[kernel_check](../lib/checker.rb) は公式の Kernel.check と同じく、式の型を返す。
既存の `check(term, expected)` は期待する型との一致を検査する。
単独の式を検査する間だけ宇宙パラメータの一覧を nil にし、
成功しても例外が出ても [with_levels](../lib/environment.rb) が元の一覧に戻す。
負の宇宙レベルなど、形が不正な入力はどちらでも拒否する。

### 同じ 0 の二つの表現

```mermaid
flowchart TD
  Z["Nat.zero"] --> W["whnf だけなら Nat.zero のまま"]
  Z --> A["Nat.succ の引数として読む"]
  A --> B["数値 0 に 1 を加える"]
  B --> C["リテラル 1"]
  Z --> D["リテラル 0 と定義的に等しい"]
  R["再帰子の簡約で現れる Nat.zero"] --> D
```

[numeric_operand](../lib/nat_reduction.rb) が演算の入口で二つの表現をそろえる。
等価性の判定では、簡約を始める前と、簡約して初めて 0 が見えた後の両方で確認する。
[公式比較の RAW 行](../tools/Diagnostics.lean) は、式を検査できたかと、弱頭簡約で
何が得られたかを別々に示す。たとえば未登録の自由変数は型を推論できないが、
簡約だけを実行すると同じ変数が返る。

## 63. 引数が足りないコンストラクタを比較する

フィールドが一つの構造体 `Wrapped` を考える。そのフィールドの型は、
値が一通りしかない `Unit` だ。`Wrapped.mk` と、実装を知らない関数
`wrap : Unit → Wrapped` は、どちらも引数をまだ受け取っていない。

```mermaid
flowchart TD
  A["Wrapped.mk と wrap"] --> B["型がどちらも Unit → Wrapped"]
  B --> C["同じ局所変数 x : Unit を両方に渡す"]
  C --> D["Wrapped.mk x と wrap x"]
  D --> E["構造体の η 規則で x と (wrap x).val を比較"]
  E --> F["どちらも Unit の値なので等しい"]
```

フィールドの型を Nat にすると、未知の関数が入力をそのまま返すとは限らない。
この場合は等しいと判定できない。[比較試験](../tools/DefEq.lean) はこの二例の
左右を入れ替え、型パラメータだけを持つ構造体と、後のフィールドの型が
前の値に依存する構造体も調べる。

[record_eta?](../lib/reduction.rb) は不足している引数の数だけ文脈を伸ばす。
たとえば二つ補うなら、先に追加した仮引数が `var(1)`、後が `var(0)` になる。
すでに渡されていた式の自由な番号は 2 だけ増やし、新しい変数と混同しないようにする。

### 比較に失敗した理由を区別する

| Lean | Ruby | 例外が起きたとき |
| --- | --- | --- |
| Kernel.isDefEq | kernel_is_def_eq? | MiniLean::Error を呼び出し元に渡す |
| Kernel.isDefEqGuarded | kernel_is_def_eq_guarded? | カーネルの例外を false に変える |

同じ未登録定数を二つ渡すと、構造が一致するので型を調べる前に true になる。
その定数と 0 を比べると、型の検索で失敗する。比較が成功しても、式が正しく
型付けされている保証にはならない。単独の式の型を調べるには前節の
`kernel_check` を使う。[実行用の Ruby コード](../tools/def_eq_probe.rb) は
`ruby tools/def_eq_probe.rb` で両方の API を公式版と比較する。

## 64. モジュールが分かっても、型を持つ定数とは限らない

`Init.Core` に含まれる `Quotient.mk._boxed` はコード生成のための補助名だ。
公式の環境に所属モジュールを尋ねると Init.Core と分かる。一方、
カーネルの定数表にこの名前の宣言はない。そこで Ruby でも、モジュール番号を
調べるための補助名の表と、型検査に使う宣言の表を分ける。

```mermaid
flowchart TD
  N["名前を受け取る"] --> M["module_index_for"]
  N --> T["kernel_check で定数の型を調べる"]
  M --> Q{"末尾が _boxed などの形式か"}
  Q -->|はい| E["補助名の出所を優先"]
  Q -->|いいえ| D["通常の宣言の出所を優先"]
  E --> F["見つからなければもう一方を検索"]
  D --> F
  T --> C["宣言の表だけを検索"]
  C -->|補助名しかない| U["unknownConstant"]
```

[環境の実装](../lib/environment.rb) では最後の名前成分が `_boxed` または
`_redArg` に一致する場合と、`_closed_`、`_lam_`、`_elambda`、`_cstage`
で始まる場合に補助名の表を先に見る。`f._boxed.more` の末尾は `more`
なので通常の宣言の表が先になる。

`ruby tools/module_replay.rb Init.Core` で [公式モジュール](../tools/Module.lean) から
補助名も読み出し、Ruby で求めた番号を公式の getModuleIdxFor? と照合する。
Lean 4.37.1 で CODEGEN 行に出る 4,347 件は依存先を含む補助名の数であり、
検査する 4,493 宣言の件数には加えない。

## 65. 再帰子が止まったときに残す式

`n` を値の分からない自然数とする。`Nat.rec` は主引数が 0 なら初期値を返し、
後者なら一段分の計算を進める。どちらかを調べるために主引数を簡約するが、
分岐を選べなかったときには、その調査結果を元の式に書き戻さない。

```mermaid
flowchart TD
  A["Nat.rec … ((fun x => x) n)"] --> B["主引数を調べる"]
  B --> C["恒等関数の適用を簡約すると n"]
  C --> D{"0 か後者か分かる？"}
  D -->|はい| E["該当する分岐を計算する"]
  D -->|いいえ| F["元の Nat.rec … ((fun x => x) n) を返す"]
```

式を長く残すほうが速いこともある。たとえば n の位置にビット演算があると、
展開結果は再帰定義を含む大きな式になる。元の形を保つと、両辺に共通する
ビット演算の引数だけを比べられる。公式の `Nat.trailingZeros_eq_bits` の
再検査では、この違いが Ruby のスタックを使い切る原因になった。

もう一つ、[同じ定義を展開する直前の比較](../lib/delta.rb) では最後の引数から調べる。
常に 0 を返す二引数関数 f と、計算するとサイズ上限を超える式 B を使ってみよう。

| 比較 | 最初に調べるもの | 結果 |
| --- | --- | --- |
| f B 0 と f 0 1 | 0 と 1 | 引数が違うので f を展開し、両辺とも 0 |
| f 0 B と f 1 0 | B と 0 | B の計算で上限に達する |

[公式との比較試験](../tools/NatSize.lean) では ORDER 行がこの二例、
STUCK 行が分岐を選べなかった再帰子の構造比較に対応する。

## 66. 宣言を検査せずに読み込むと何が起きるか

**証明の正しさを確かめるときは、通常の theorem を使う。**
Lean の Kernel.Environment.addDeclWithoutChecking は、入力を信頼する場合の
別の入口だ。Ruby の [add_decl_without_checking](../lib/trusted_import.rb) も
型検査を省く。次の図で、同じ入力がどう扱われるかを追ってみよう。

```mermaid
flowchart TD
  A["もとの環境"] --> B["主張は 0 = 1、証明は 0 = 0 の反射律"]
  B --> C["通常の theorem"]
  C --> D["証明の型と主張が違うため拒否"]
  B --> E["add_decl_without_checking"]
  E --> F["別の環境に主張と証明を記録"]
  F --> G["その環境では定理名から 0 = 1 を参照できてしまう"]
  A --> H["もとの環境には定理名が存在しない"]
```

返された環境で後から通常の検査を行っても、すでに登録された定理の証明を
自動で検査し直すことはない。[回帰テスト](../test/trusted_import_test.rb) では
定理名の型が引けることと、証明そのものの検査が失敗することを別々に確認する。
公式モジュールの再検査は [ModuleReplay](../tools/module_replay.rb) が
空の環境から通常の登録処理を使って行う。

| 宣言 | 検査省略時の動作 |
| --- | --- |
| 公理、定義、定理、不透明宣言 | 型や本体の正しさを検査せずに記録する |
| 相互定義 | 空のグループと先頭が safe のグループは拒否する。同名のメンバーは最後のものが残る |
| 帰納型 | 通常どおり検査し、再帰子を生成する |
| 商型 | 通常どおり Eq の条件を検査する |

`ruby tools/trusted_import_probe.rb` は [Lean 側の比較例](../tools/TrustedImport.lean) を実行する。
たとえば `IMPORT duplicate false true true` は、通常は拒否、検査省略なら受理、
同名の定義のうち最後に渡した本体 0 が残った、という意味だ。

同名上書きでは、宣言の情報と import 元の番号を別々に扱う。
公式カーネルの `constants.insert` は新しい定数情報を返す環境に登録する一方、
`getModuleIdxFor?` は import した `constants.map₁` を調べるため、置換前の所属先が残る。
Lean 4.37.1 の比較では `OVERWRITE true true true` となり、元の名前が存在したこと、
カーネル側で新しい型に置き換わったこと、import 元 index が保持されたことを示す。
Ruby 側も本体・型・公開用の別型・可視性を新しい宣言に合わせて更新し、所属先だけを保持する。

```mermaid
flowchart TD
  A["Imported の x と所属 index 0"] --> B["信頼済み入口で x を再登録"]
  B --> C["定数表: 新しい型・本体"]
  B --> D["import 表: index 0 を保持"]
  C --> E["Ruby の公開/内部型と可視性を初期化"]
  D --> F["module_name_for(x) は Imported"]
```

比較用コードでは高レベル `Environment.find?` と `toKernelEnv.find?` も別々に出力する。
実測では前者は以前の値を返し、後者は置き換え後の値を返す。この差を含め、
再検査用 Ruby 環境の照会は公式カーネル環境の定数表に合わせている。

## 67. 宣言を一つ加えた新しい環境を返す

公式の Kernel.Environment.addDeclCore に対応する入口が
[add_decl_core](../lib/declaration.rb) だ。ここでは同じ名前に二つの値を割り当て、
別々の環境で何が見えるかを確かめる。リポジトリのルートで Ruby を起動して試せる。

```ruby
require_relative "lib/prelude"

base = MiniLean::Prelude.new
decl = { name: "answer", type: base.const("Nat") }
left  = base.add_decl_core(:definition, **decl, value: base.nat(1))
right = base.add_decl_core(:definition, **decl, value: base.nat(2))

p base.find_constant("answer")               # nil
p left.whnf(left.const("answer"))            # ["nat", 1]
p right.whnf(right.const("answer"))          # ["nat", 2]
```

```mermaid
flowchart TD
  B["base に answer はない"] --> L["1 の型を検査"]
  B --> R["2 の型を検査"]
  L --> A["left に answer = 1"]
  R --> C["right に answer = 2"]
  A --> D["もう一度 answer を登録"]
  D --> E["alreadyDeclared。left は元のまま"]
```

最初の引数で宣言の種類を指定する。通常の登録と前節の検査省略には同じデータを渡せる。

| 種類 | 主な引数 |
| --- | --- |
| :axiom | name、type |
| :definition、:opaque、:theorem | name、type、value。定理の場合の value は証明項 |
| :mutual | members に定義の配列を渡す。全員の safety と levels が一致する必要がある |
| :inductive | families、共通パラメータ数 parameters、宇宙パラメータ levels |
| :quotient | 追加の引数は不要。環境に Eq が必要 |

[環境の複製](../lib/environment.rb) は登録済みの式を共有し、宣言の表を複製する。
式の配列は登録した後に変更しない。型エラーや中断で例外が発生すると、
作業中の環境は呼び出し元に返らない。上限の設定はこの一回の検査に適用する。
ハートビートの累計は同じスレッドで次の検査に引き継ぐ（第85節）。
`max_heartbeats` は Ruby の処理ステップを数えるため、公式版と同じ数値で
必ず同時に停止するとは限らない。

調査用の `find_constant` は定理や不透明宣言の本体も返す。この二つのうち
簡約で展開するのは定理だけだ。[get_diagnostics](../lib/diagnostics.rb) は展開回数と計測の
有効状態を保存する。`right.set_diagnostics(left.get_diagnostics)` の結果は、
right の宣言と left の診断情報を持つ新しい環境になる。

## 68. 定数の本体を読めることと、比較中に展開できること

Lean の `opaque` という語は、宣言の種類と展開の優先順位の両方に現れる。
Ruby で両方を作り、同じ値を登録してみよう。

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
n = k.const("Nat")
k.definition("Late", n, k.nat(2), hint: :opaque)
k.declare("Hidden", n, k.nat(2), opaque: true)

p k.find_constant("Late").details     # {all: ["Late"], hint: :opaque}
p k.find_constant("Hidden").details   # {all: ["Hidden"]}
p k.whnf(k.const("Late"))             # ["nat", 2]
p k.whnf(k.const("Hidden"))           # ["const", "Hidden", []]
```

```mermaid
flowchart TD
  A["find_constant で宣言を調べる"] --> B{"宣言の種類"}
  B -->|definition| C["本体と展開ヒントを取得"]
  C --> D["abbrev は先に、opaque は後で展開"]
  B -->|opaque または theorem| E["本体を調べられるが、簡約では展開しない"]
  B -->|quotient| F["quot_kind から役割を読む"]
```

[定数情報](../lib/environment.rb) の `details[:all]` は元の相互定義に含まれる
宣言名の一覧である。たとえば公式の `Lean.Syntax.getTailPos?` には、その内部の
ループの名前も記録される。名前が一覧にあるだけではその宣言を参照できない。
参照の可否は実際に登録された定数の表で決まる。

[商型](../lib/quotient.rb) の `details[:quot_kind]` は Quot が type、
Quot.mk が ctor、Quot.lift が lift、Quot.ind が ind になる。
Quot.sound は別に登録した公理なので、この四つには含まれない。

`ruby tools/module_replay.rb Init.Core` は依存先を含む定義 3,163 件、
定理 663 件、不透明宣言 17 件について宣言の種類と一覧を照合し、
定義では展開ヒントも照合する。商型の四つの種別は
[別の比較試験](../tools/info_probe.rb) で確かめる。

## 69. 型が合っても、再帰子の情報が違ったら？

たとえば `Nat.rec` の結果の型を決める関数（motive）は一つで、
ゼロと後者の計算を指定する引数（minor premise）は二つある。
この二つの個数を取り違えると、どこからが分岐の引数かを誤ってしまう。

```mermaid
flowchart TD
  A["Lean の ConstantInfo"] --> B["公式の期待値を details に保存"]
  A --> C["Nat の宣言と zero・succ の型"]
  C --> D["Ruby で帰納型を検査し Nat.rec を生成"]
  D --> E["constant_info から motives = 1、minors = 2 を読む"]
  E --> F{"全項目が一致するか"}
  B --> F
  F -->|いいえ| G["宣言名と両方の値を表示して停止"]
  F -->|はい| H["次の宣言へ"]
```

[出力側](../tools/Module.lean) と [比較側](../tools/module_replay.rb) を
並べて読むと、同じ値を得るまでの経路が分かる。

| 対象 | 照合する情報 |
|---|---|
| 全宣言 | 種類、安全性区分、宇宙パラメータの個数 |
| 帰納型 | パラメータ数、添字数、入れ子の数、再帰性、反射性、構築子の並び |
| 構築子 | 親の型、何番目か、パラメータ数とフィールド数 |
| 再帰子 | パラメータ数、添字数、motive 数、分岐数、K 規則の適用可否 |
| 商型 | 四つの定数それぞれの役割 |

安全性や展開ヒントは入力から受け継ぐので、ここで確認できるのは登録時に
情報が失われなかったことまでである。再帰子の計算規則は別途、生成された
右辺の式まで比較する。`Init.Core` の依存先を含む 4,493 宣言では、
再帰子 199 個に対して計算規則が 241 個ある。部分検査でも選択した
宣言とその依存先のうち、登録に成功した宣言の情報を照合する。

## 70. 失敗した相互定義は、どの環境から見えるか

`firstProbe : Nat` の本体が `secondProbe` を参照し、`secondProbe : Nat`
の本体には誤って型そのものの `Nat` を書いたとする。最初の参照を検査するには
両方の名前が必要になる。二つ目の検査で、期待した `Nat` と実際の
`Sort 1` が一致せず、グループ全体が失敗する。

```mermaid
flowchart TD
  A["元の環境"] --> B["枝を作り、二つの型を検査"]
  B --> C["両方の名前を仮登録"]
  C --> D["firstProbe から secondProbe を参照できる"]
  D --> E["secondProbe の本体で型不一致"]
  E --> F["例外に検査中の環境を複製"]
  F --> G["ensure で仮登録を取り消す"]
  G --> H["呼び出し元の環境には両方とも存在しない"]
  F --> I["例外の環境では両方の型を調べられる"]
```

[相互定義の処理](../lib/environment.rb) は Ruby の `rescue` が
`ensure` より先に実行されることを利用する。[add_decl_core](../lib/declaration.rb)
の外側で `MiniLean::Error` を捕まえたら、`error.environment` で検査時の環境、
`error.declaration` で型不一致になった宣言全体、`error.details[:actual]` で
本体から推論した型を読める。通常の安全な定義では登録前に本体を検査するため、
この環境から失敗した定義自身は見えない。環境の表は複製し、項は共有するので、
入力の配列は変更しないこと。

`ruby tools/diagnostic_probe.rb` で公式版と比較する。`DETAIL mismatch true`
が通常の定義、`DETAIL mutual true` が上の相互定義の結果である。

## 71. 相互定義のどの誤りを先に報告するか

二つの宣言 A、B を一緒に登録するとき、A の型が未登録の名前を参照し、
B の安全性区分も A と食い違っていたら、どちらの誤りが見えるだろうか。

```mermaid
flowchart LR
  A["A の安全性・宇宙"] --> B["A の名前・型"]
  B -->|成功| C["B の安全性・宇宙"]
  B -->|型に未知の定数| E["unknownConstant"]
  C -->|不一致| F["other"]
  C -->|一致| D["B の名前・型"]
  D -->|成功| G["両方を仮登録"]
  G --> H["A の本体"] --> I["B の本体"]
```

この例では A の型で止まる。未知の名前を A の本体に移すと、
B の安全性の不一致が先に見つかる。B 自身に両方の誤りがある場合も、
安全性が先になる。[mutual](../lib/environment.rb) の最初のループで
各宣言の注釈と型を続けて検査するのは、この順序を保つためである。
[公式版との比較](../tools/Diagnostics.lean) では、B の宇宙パラメータだけが
異なる場合も含めて四つの組み合わせを確かめている。

## 72. let の名前はいつ必要になるか

次の項は内側の定義で失敗する。`Nat` は型なので、自然数を期待する場所に
そのまま渡すと、推論した型が `Sort 1` になる。

```ruby
n = const("Nat")
inner = bind(n, n, var(0), name: "inner")
term = bind(n, nat(0), inner, name: "outer")
```

```mermaid
flowchart TD
  A["outer の値 0 を検査"] --> B["文脈に outer を追加"]
  B --> C["inner の値 Nat を検査"]
  C --> D{"型は Nat か"}
  D -->|いいえ| E["letTypeMismatch を返す"]
  E --> F["details の name は inner"]
  E --> G["context にあるのは outer だけ"]
  D -->|はい| H["inner を追加して本体を検査"]
```

[bind](../lib/terms.rb) は名前を配列の末尾に置く。名前を省略したときは
従来の四要素の配列を使える。どちらの形式でも `var(0)` は一番近い束縛を
指す。名前の違いだけで計算結果が変わることはない。

[extend_definition](../lib/context.rb) は名前を局所定義に保存する。たとえば
`let T := Nat; fun x : T => x` の推論結果には T が現れるため、
`close_definitions` が結果の型を再び同じ名前の let で包む。結果の型が T を
参照しなければ、この束縛を取り除く。

## 73. 深い自然数の計算を複数のスタックに分ける

公式の `Char.ofOrdinal` の証明では、変数を含む `x + 2049` と
`(x + 2048) + 1` を比較する場面がある。x の値が分からないので、
両辺を整数として一度に足すことはできない。加算の再帰定義を展開すると、
次の部分式を簡約するために、さらにその内側の式が必要になる。

```mermaid
flowchart TD
  A["親の弱頭簡約を開始"] --> B{"子の結果が表にあるか"}
  B -->|ある| C["結果を使って親を計算"]
  B -->|ない| D{"この区間で4段に達したか"}
  D -->|いいえ| E["通常の Ruby 呼び出しで子を計算"]
  E --> C
  D -->|はい| F["親の位置を保存して子の Fiber を開始"]
  F --> G["子の結果を親の呼び出し位置に返す"]
  G --> C
  C --> I["親の結果を保存"]
```

[ComparisonCache](../lib/comparison_cache.rb) は `Fiber.new { yield }.resume`
で親の呼び出しを一時停止する。子の計算が終わると、その結果が
`resume` の戻り値になる。同じ項でも局所変数の意味が違えば、
結果を共有しない。計算中の項が再び自分を要求したら循環として止める。

4 は Ruby 側でスタックを分ける間隔だ。どの Fiber でも同じ
`Budget` を使い、カーネルの深さと消費量を引き継ぐ。
[回帰テスト](../test/spine_reduction_test.rb) では数値 0 に
`Nat.succ` を 65 回適用する。各段で適用と関数の先頭を一度ずつ
調べるので 130 回で成功し、129 回で時間切れになる。

### 同じ関数の引数を比べ、必要なら定義を開く

次の二つの関数で、引数が異なるときに何が起こるか試してみよう。

```lean
def passNat (x : Nat) := x
def ignoreNat (_ : Nat) := 0

#reduce passNat (passNat 1)
#reduce ignoreNat (ignoreNat 1)
```

最初の結果は 1、次は 0 だ。左右で一番内側の数を 0 と 1 に変えて比較すると、
どちらの関数も引数の比較は失敗する。そこから先の判定が異なる。

```mermaid
flowchart TD
  A["同じ定義 f を使った f 0 と f 1"] --> B{"0 と 1 は等しいか"}
  B -->|いいえ| C["引数だけでは一致を示せなかったと記録"]
  C --> D["f の定義を両側で開く"]
  D -->|passNat| E["0 と 1 が残るので不一致"]
  D -->|ignoreNat| F["どちらも 0 なので一致"]
```

`f (f (…))` では内側を比べ終えた後、外側の定義を開くか決める位置に戻る。
[unfold_pair](../lib/delta.rb) が引数の比較で使う
[with_comparison_branch](../lib/comparison_cache.rb) は、この戻り先を残したまま
16段ごとに子の Fiber に処理を渡す。弱頭簡約の4段と同様、16段は Ruby 側の実装上の選択だ。
途中で上限を超えたり中断されたりした場合も、`ensure` で比較前の段数に戻す。

[テスト](../test/delta_test.rb) では同じ比較器を使い、1,024段の式で深さ超過、
中断、制限なしでの成功を順に確かめる。入力の一方が `0`、もう一方が
`Nat.zero` の場合は、表記が異なるので最初の構造比較だけでは終わらない。

## 74. 射影と後者が交互に現れる比較

自然数を一つ格納した構造体を `Box` とする。次の式では箱を開くたびに
後者関数 `Nat.succ` が現れる。両辺から後者を一つずつ外すと、今度は
また射影が現れる。

```mermaid
flowchart TD
  A["比較する二項を受け取る"] --> B{"射影から値を取り出せるか"}
  B -->|はい| C["例　Box.mk の第0フィールドから succ x を得る"]
  C --> D["NextPair に次の二項を入れる"]
  B -->|いいえ| E{"両辺から同じ数の後者を外せるか"}
  E -->|はい| F["例　succ x と 3 から x と 2 を得る"]
  F --> D
  D --> A
  E -->|いいえ| G["ほかの等価性規則を試す"]
```

[compare_once](../lib/reduction.rb) は真偽値か `NextPair` を返す。
次の組の答えがそのまま元の答えになる場合は、呼び出し元に戻るための
情報を積まず、`compare_terms` のループで次の組を処理できる。

もう一つの注意点は、箱の型を調べるときの検査範囲である。
通常の `infer` は構築子の引数も調べる。型検査済みの項を比較する
`known_type` では、構築子の型から結果の型を計算できる。
この区別を [infer_chain](../lib/checker.rb) にも渡すと、
外側の箱の型を求めるたびに内側の箱をすべて検査する必要がなくなる。
[回帰テスト](../test/delta_test.rb) は1,024段の式で一致と不一致を試し、
通常の型推論では箱に入れた値の型の誤りを検出することも確認する。

## 75. ラムダ式の引数名と暗黙指定はどこへ行くか

恒等関数の型を推論してみよう。外側の型引数 T は暗黙、内側の値 x は明示にする。

```ruby
identity = lam(sort(1), lam(var(0), var(0), name: "x"), name: "T", info: :implicit)
checker.kernel_check(identity)
# ["pi", ["sort", 1], ["pi", ["var", 0], ["var", 1], "x", "default"], "T", "implicit"]
```

```mermaid
flowchart TD
  A["λ {T : Type} (x : T) => x"] --> B["T と x の型を順に検査"]
  B --> C["本体 x の型は T。x の外側なので var 1"]
  C --> D["内側を Π で閉じる。x は default"]
  D --> E["外側を Π で閉じる。T は implicit"]
  A --> F["別の恒等関数との比較"]
  F --> G["名前と暗黙指定を除き、引数の型と本体を比較"]
```

| Lean の表記 | Ruby の info | 用途 |
|---|---|---|
| `(x : T)` | `:default` | 明示引数 |
| `{x : T}` | `:implicit` | 暗黙引数 |
| `⦃x : T⦄` | `:strictImplicit` | 後続の明示引数を待つ暗黙引数 |
| `[x : C]` | `:instImplicit` | 型クラスのインスタンス引数 |

[型推論](../lib/checker.rb) は元の λ の情報を結果の Π に写す。
暗黙引数を補うのはエラボレータの仕事なので、Ruby の `app` には
型引数も渡す。[比較試験](../tools/Diagnostics.lean) は公式の
`Kernel.check` で名前と区分を読み、`Kernel.isDefEqGuarded` で
明示引数に書き換えた関数との等価性を確かめる。

名前のない教材の式では、表示名と暗黙指定を外してから変数番号、
引数の型、関数適用の順序などの構造を比較できる。公式モジュールの
[計算規則の照合](../tools/signature.rb) では次節のとおり名前も比較する。

## 76. Nat.rec の motive はなぜ暗黙引数になるのか

再帰子の型を作るとき、後ろの明示引数の型を見れば分かる変数は省略できる。
たとえば `Nat.rec` のゼロの場合に渡す値は `motive Nat.zero` 型なので、
その型に `motive` が現れる。Ruby では [infer_implicit_inputs](../lib/recursor.rb)
が引数の列を右から左へ調べる。

```mermaid
flowchart TD
  A["共通の引数列を用意"] --> B["型を作る経路"]
  A --> C["計算規則を作る経路"]
  B --> D["succ の分岐で n と n_ih を束縛"]
  D --> E["zero や succ の型から motive が分かる"]
  E --> F["Π の motive は implicit"]
  C --> G["元の指定で λ を組み立てる"]
  G --> H["λ の motive は default"]
```

すでに暗黙の引数でも、後続の明示引数から推論できる場合はその型をたどる。
結果の型だけに現れる変数は対象外である。構築子のない空の型では、
分岐が一つもないため `motive` は明示引数のままになる。

再帰するフィールド `tail` には帰納法の仮定 `tail_ih` が対応する。
マクロが生成した変数名にスコープが付くときは、スコープの手前に
`_ih` を挿入する。相互帰納型では宣言順に `motive_1`、`motive_2` と名付ける。

### 名前をどこで区切るか

Lean の名前は成分の列で、各成分は文字列か自然数を持つ。
Ruby 版の [hypothesis_name](../lib/recursor.rb) はエクスポートされた表示名を読む。
`tree.«a.b»` の場合は `tree` と `a.b` の二成分になる。引用符の中の点は区切りに使わない。

```mermaid
flowchart TD
  A["child.7._@.Demo._hyg.42"] --> B["スコープを外して child.7 を得る"]
  B --> C{"最後の成分は自然数か"}
  C -->|はい| D["新しい成分を加える → child.7._ih"]
  C -->|いいえ| E["文字列の末尾に _ih を付ける"]
  D --> F["スコープを戻す"]
  E --> F
  F --> G["この例では child.7._ih._@.Demo._hyg.42"]
```

| 再帰引数の表示名 | 帰納法の仮定の表示名 | 理由 |
| --- | --- | --- |
| `[anonymous]` | `_ih` | 元の名前に成分がない |
| `_` | `__ih` | 文字列のアンダースコアが一つある |
| `3` | `3._ih` | 自然数の後ろに成分を加える |
| `«7»` | `«7_ih»` | 数字を文字列として扱う |
| `tree.«a.b»` | `tree.«a.b_ih»` | 引用された一成分の末尾に付ける |

比較試験では再帰引数を `{child : outParam NameTree}` の形にする。
再帰子の分岐では `child` が暗黙引数のまま残り、型の外側の `outParam` は外れる。
追加される `child_ih` は明示引数になる。名前、型、暗黙指定の三つを分けて見ると、
元の引数から何を引き継いだかが分かる。

`ruby tools/module_replay.rb Init.Core` は宇宙変数の名前を宣言順に対応させ、
再帰子199個の型と241件の計算規則の右辺を、束縛名と暗黙指定まで含めて照合する。

## 77. 同じ計算をする二つの式を、別々に保存する理由

`fun x : Nat => x` と `fun y : Nat => y` は同じ値を返す。一方、
公式版が選んだ引数名を調べるときには、元の名前を両方とも読み出したい。
この違いは、式をファイルに書き出す前にどの表を使うかで決まる。

```mermaid
flowchart LR
  X["λ x => x"] --> A["ExprStructMap"]
  Y["λ y => y"] --> A
  Z["λ {x} => x"] --> A
  A --> B["明示 x の行"]
  A --> C["明示 y の行"]
  A --> D["暗黙 x の行"]
  B --> E["共通の本体 var 0"]
  C --> E
  D --> E
```

[TermTable.lean](../tools/TermTable.lean) の末尾では、この三つに
異なる参照番号を割り当て、最初の式をもう一度登録すると同じ番号が
返ることを `#eval` で確認している。Ruby の処理を始める前に、
比較対象の情報が出力時に失われていないかを調べるためのテストである。

## 78. 商型の関係 r はどこで指定するか

型 α の二つの値を同じものと見なす条件を `r : α → α → Prop` とする。
たとえば自然数を偶数と奇数の二組に分けるには、2 で割った余りが同じ
ことを r に選ぶ。代表元 3 を商に入れる時点では、3 だけを見ても
どの関係で分けるのか分からない。そこで `Quot.mk r 3` と書く。

```mermaid
flowchart LR
  A["関係 r を明示"] --> B["Quot r"]
  A --> C["Quot.mk r 3"]
  C --> D["q の型は Quot r"]
  D --> E["Quot.lift で r を推論"]
  D --> F["Quot.ind で r を推論"]
  E --> G["代表元に関数を適用"]
  F --> H["代表元の場合の証明を適用"]
```

[declare_quotient](../lib/quotient.rb) では、α は常に暗黙で、
r は型と構築子では明示、二つの除去規則では暗黙にする。
`Quot.lift` の β は結果の型、`Quot.ind` の β は商の値に対する命題である。
暗黙指定は Lean が引数を補うための情報なので、Ruby の項には r も含める。

登録前には `Eq` を検索する。名前が存在しない場合は
`unknownConstant Eq`、公理として存在するなど宣言の形が違う場合は
`other` になる。次に四つの名前が使用中か調べ、衝突した名前を
`alreadyDeclared` で返す。`Quot.sound` は別の公理なので、
その名前だけが使用中でも四つの組み込み定数を登録できる。
[比較試験](../tools/Quotient.lean) はこの違いを例外の対象名まで調べる。

## 79. 型エラーが起きた場所の変数を調べ直す

`fun {T : Type} (x : T) => let y : T := x; Nat.succ y` を考える。
`Nat.succ` は自然数を受け取るが、ここでは T が何型か決まっていない。
エラーを調べるときは y の型を知りたい。式の中での番号は、どの束縛の
内側にいるかで変わるため、そのまま別の式と見比べるのは難しい。

```mermaid
flowchart LR
  T["T : Type（暗黙）"]
  X["x : T"] -->|型| T
  Y["y : T := x"] -->|型| T
  Y -->|値| X
  A["Nat.succ y"] -->|引数| Y
  A -->|期待する引数の型| N["Nat"]
```

[DiagnosticScope](../lib/context.rb) は外側から順に束縛を開き、
変数ごとに一つの識別子を割り当てる。名前が同じでも識別子は別になる。
元の項は `error.details`、識別子に置き換えた項は `error.scope.details`
で読める。次の例はリポジトリのルートで Ruby から実行できる。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

checker = MiniLean::Prelude.new
bad = app(const("Nat.succ"), var(0))
body = bind(var(1), var(0), bad, name: "y")
fn = lam(sort(1), lam(var(0), body, name: "x"), name: "T", info: :implicit)

begin
  checker.kernel_check(fn)
rescue MiniLean::Error => error
  raise unless error.kind == :appTypeMismatch
  scope = error.scope
  t, x, y = scope.entries
  branch = error.environment.in_local_context(scope.entries)
  p scope.entries.map(&:name)                        # ["T", "x", "y"]
  p branch.kernel_check(y.variable) == t.variable     # true
  p branch.whnf(y.variable) == x.variable             # true
end
```

`in_local_context` は環境を複製し、各変数の型と値を検査してから追加する。
たとえば T より前に x を追加すると、x の型を調べる段階で失敗する。
検査中に使う文脈の先頭は最も内側の変数だが、復元用の `entries` は
依存先を先に登録できるよう外側から並べてある。

## 80. nondep を付けた局所変数は 0 に簡約されるか

局所文脈に `x : Nat := 0` を入れ、`nondep` を有効にしてみよう。
Lean 4.37.1 では、局所宣言から値を読む操作とカーネルの弱頭簡約とで、
同じ変数について次の結果が得られる。

```mermaid
flowchart TD
  X["x : Nat := 0、nondep は true"] --> A["LocalDecl.value?"]
  A --> B["通常は none"]
  A --> C["allowNondep を付けると some 0"]
  X --> D["Kernel.whnf で x を簡約"]
  D --> E["0"]
  X --> F["Kernel.isDefEq で x と 0 を比較"]
  F --> G["true"]
```

Ruby では [Entry#visible_value](../lib/context.rb) が通常の読み出しに対応する。
`entry.visible_value(allow_nondep: true)` なら元の値を読める。
カーネルの動作は次のように確かめられる。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

k = MiniLean::Prelude.new
k.assuming(const("Nat"), nat(0), name: "x", nondep: true) do |x|
  p k.whnf(x)                       # ["nat", 0]
  p k.kernel_is_def_eq?(x, nat(0))  # true
end
```

式の中の let にも同名のフラグがある。[bind](../lib/terms.rb) で
`nondep: true` を指定すると、配列の第6要素に true を保存する。
名前だけが異なる式と違って、フラグが異なる式は構造比較で区別する。
代入してもフラグは残るが、型推論が結果の型を包むために新しく作る
let は通常の let になる。[公式比較](../tools/Diagnostics.lean) の
`LOCAL` は局所文脈、`LETEXPR` は式に対する試験である。

## 81. 同じ関数の型を二度調べると、別名を何回展開するか

型 `A0` を `Nat → Nat` と定義し、その後は `A1 := A0` のように
一つ前の型に別名を付ける。最後に `f : A2047` を宣言して
`Nat.add (f 0) (f 1)` を検査すると、二つの適用で f の型が必要になる。

```mermaid
flowchart TD
  A["f 0 を検査"] --> B["A2047 の弱頭正規形を検索"]
  B -->|初回| C["別名をループでたどる"]
  C --> D["A0 の本体 Nat → Nat を得る"]
  D --> E["A2047 の簡約結果を保存"]
  F["f 1 を検査"] --> G["A2047 の弱頭正規形を検索"]
  E --> G
  G -->|保存済み| H["Nat → Nat を再利用"]
```

[whnf_core](../lib/kernel_reduction.rb) は別名を一つたどるたびに中断と
計算量を確認する。次の別名に移るだけなら再帰の深さは増えない。
得られた型を共有する範囲は同じ検査の中に限る。
[公式試験](../tools/Diagnostics.lean) は再帰上限を1に設定し、先頭と
末尾の展開回数を観測する。出力 `ALIASES 2048 1 1` の最後の二つの数は、
A0 と A2047 がそれぞれ一度だけ展開されたことを示す。

診断を有効にした環境から、集計だけを変えた環境も作れる。
次の例では `record_unfold` で展開を一回記録し、元の集計と比べる。

```ruby
require_relative "lib/prelude"
base = MiniLean::Prelude.new.enable_diag
one = base.get_diagnostics.record_unfold("A0")
branch = base.set_diagnostics(one)
p base.unfold_counts               # {}
p branch.unfold_counts             # {"A0"=>1}
p branch.reset_diag.unfold_counts  # {}
p branch.unfold_counts             # {"A0"=>1}
```

## 82. 定理の本体が nil に見えるのに、なぜ簡約できるのか

[公式版での実験](../tools/ConstantInfo.lean) では `SampleT` を
`0 = 0` の証明、`SampleO` を値が 1 の不透明宣言として登録する。
どちらも通常の `value?` は空だ。では、式の先頭を計算する
`Kernel.whnf` に名前を渡すと何が返るだろう。

```mermaid
flowchart LR
  T["SampleT"] --> Q["constant_info で照会"]
  O["SampleO"] --> Q
  Q --> N["value は nil"]
  T --> R["whnf が証明を展開"]
  R --> E["先頭は Eq.refl"]
  O --> S["whnf が停止"]
  S --> K["先頭は SampleO"]
```

[Ruby の環境](../lib/environment.rb) では、定理の証明を型と一緒に
`@schemes` に保存する。照会用のコピーを作るときだけ本体を隠す。
定理に付ける `:opaque` は、二つの式を比べる際に展開を後回しにする
[優先度](../lib/delta.rb) を表す。一方、`opaque` 宣言の本体は
`@hidden_values` に保存するので、簡約器が参照する本体は空になる。

この違いは第 61 節の文字列にも現れる。公式の `String.ofList` は証明を
補助定理に分けてある。補助定理の名前で簡約を止めても、証明の型は合っている。
同じ命題の証明を等しいと扱うため、等価性のテストだけではこの差を見落とす。
`ruby tools/utf8_probe.rb` の VALID 行は、証明の先頭と全引数が期待した式と
一致するかを示す。EXPLICIT 行の二つの真偽値は、順に証明の構造の一致と、
文字列そのものの定義的等価性を示す。

## 83. エラーが起きた場所で変数の型を調べ直す

`fun (x : Nat) => x 0` は、自然数を関数として呼び出している。
型検査が失敗して Ruby が rescue 節に入る頃には、ラムダの内側にいたときの
束縛はもう使えない。そこで [例外](../lib/diagnostics.rb) が失敗時の環境と
局所文脈を保存する。`kernel_arguments` を呼ぶと、公式の
`Lean.Kernel.Exception` の各コンストラクタと同じ順で引数を取り出せる。

```mermaid
flowchart TD
  A["ラムダの本体 #0 0 を検査"] --> B["#0 の型は Nat"]
  B --> C["funExpected が発生"]
  C --> D["env に大域宣言を保存"]
  C --> E["entries に局所宣言 x を保存"]
  C --> F["失敗した適用式 x 0 を復元"]
  D --> G["env.in_local_context(entries)"]
  E --> G
  F --> H["関数の位置にある x を取り出す"]
  G --> I["kernel_check で Nat を確認"]
  H --> I
```

```ruby
require_relative "lib/prelude"
k = MiniLean::Prelude.new
term = k.lam(k.const("Nat"), k.app(k.var(0), k.nat(0)), name: "x")
begin
  k.kernel_check(term)
rescue MiniLean::Error => error
  raise unless error.kind == :funExpected
  env, entries, application = error.kernel_arguments
  _, function, argument = application
  p argument                                  # ["nat", 0]
  p function == entries.first.variable         # true
  p env.in_local_context(entries).kernel_check(function) # ["const", "Nat", []]
end
```

`#0` は一番近い束縛を指す。復元時には式と文脈の両方に同じ自由変数を使う。
同名の変数が二つあっても、名前の文字列を頼りに変数を探す必要はない。

| 例外の種類 | Ruby で取り出す引数の順序 |
| --- | --- |
| funExpected | 環境、局所宣言の配列、適用式全体 |
| appTypeMismatch | 環境、局所宣言の配列、適用式全体、関数の型、引数の型 |
| letTypeMismatch | 環境、局所宣言の配列、名前、値の型、指定した型 |
| declTypeMismatch | 環境、登録を試みた宣言、実際の型 |
| unknownConstant | 環境、定数名 |
| interrupted | 引数なし |

単独の式には `kernel_check`、`kernel_whnf`、`kernel_is_def_eq?` を使う。
宣言の検査には `add_decl_core` を使う。これらの入口で例外に環境を添える。
内部メソッドを直接呼ぶと、環境や登録対象の宣言が nil になる場合がある。
比較用の [Lean](../tools/Diagnostics.lean) と [Ruby](../tools/diagnostic_probe.rb)
は、変数の識別子の表現が異なるため、それぞれの環境で参照先と型を確かめる。

### 型が必要な場所で、どの式を報告するか

型の別名を二つ用意し、`a : CountOuter` とします。
`CountOuter` を開くと `CountAlias`、さらに開くと `Nat` です。
値 `a` を型として使うと、カーネルは `typeExpected` を返します。
例外の最後の引数には、どの式が入るでしょうか。

```mermaid
flowchart TD
  A["∀ x : a, Nat を検査"] --> B["a の型は CountOuter"]
  C["Nat.rec の主引数の型が a と推論された"] --> D["a が命題か調べるため、その型を推論"]
  B --> E["報告用に a を保持"]
  D --> F["報告用に CountOuter を保持"]
  E --> G["CountOuter → CountAlias → Nat"]
  F --> G
  G --> H["Nat は Sort の形にならない"]
  H --> I["型検査では a を報告"]
  H --> J["命題の判定では CountOuter を報告"]
```

[比較試験](../tools/Diagnostics.lean) では、通常の Lean の入力では型検査を通らない
`(fun (A : Type) (x : A) => x) a 0` を式の部品から組み立てます。
簡約器は検査済みの式を前提に、引数の型を再検査せず、戻り値の型に
`a` を代入します。主引数が証明かどうかを調べる段階で、初めて矛盾が表面化します。
等価性判定で左辺が証明か調べるときも、同じ経路を通ります。

[ensure_sort_level](../lib/checker.rb) の `source:` はエラーに残す式です。
Ruby は省略時の値をメソッドに入る時点で決めるため、その後に
`type = whnf(type, context)` と代入しても、元の別名が `source` に残ります。

## 84. String.ofList の本体が見えなくても等しいのはなぜか

第 82 節では文字列のフィールドを取り出した。今度は文字列どうしを比べてみよう。
`"茶"` と `String.ofList [Char.ofNat 33590]` は、通常の環境では
構造体のフィールドを比べても一致する。この試験だけでは、文字列専用の
比較規則が実装されているか分からない。

[公式版の実験](../tools/DefEq.lean) は環境を分岐し、分岐先でだけ
`String.ofList` を同じ型の公理に置き換える。公理には展開できる本体がない。
弱頭簡約が関数呼び出しの形で止まることを確認してから、次の比較を行う。

```mermaid
flowchart TD
  A["左辺は文字列リテラル「茶」"] --> C{"右辺の関数は String.ofList か"}
  B["右辺は String.ofList xs"] --> C
  C -->|はい| D["左辺を String.ofList [Char.ofNat 33590] に変換"]
  C -->|いいえ| E["文字列専用の規則を使わない"]
  D --> F["通常の関数適用の比較に戻る"]
  F --> G{"xs と文字リストは定義的に等しいか"}
  G -->|はい| H["true"]
  G -->|いいえ| I["false"]
```

[Ruby の比較器](../lib/reduction.rb) は `NextPair` に変換後の二式を入れて
比較ループに戻す。リテラルが右辺にある場合も、変換した式を先に置く。
文字リストを作る [expand_string](../lib/strings.rb) は射影と共通である。

`ruby tools/def_eq_probe.rb` の末尾で、左右を入れ替えた二例と空文字列は
true、別の文字と同じ型の別関数を使う二例は false になる。各行の二つの値は
通常の判定と、例外を false に変える判定の結果を表す。

## 85. ハートビートはいつゼロに戻るか

同じ環境で `x : Nat` という公理を何度も検査する。毎回、返ってきた新しい環境は
使わず、元の環境を使う。上限を 1 にすると初回だけ成功するのはなぜだろう。

```mermaid
flowchart LR
  A["新しいスレッドで累計 0"] --> B["上限 1 で Nat の型を推論"]
  B --> C["累計 1 で成功"]
  C --> D["元の環境で再び上限 1"]
  D --> E["累計 2 で時間切れ"]
  E --> F["上限を 2 に変更"]
  F --> G["累計 3 で時間切れ"]
  G --> H["上限 4 なら累計 4 で成功"]
```

[公式ランタイム](https://github.com/leanprover/lean4/blob/v4.37.1/src/runtime/interrupt.cpp)
は上限と累計を別に管理する。[Ruby 版](../lib/resources.rb) でも
`add_decl_core` の上限は呼び出しごとに設定し、累計はスレッドに保存する。
中断は加算前に調べる。上限 0 は制限を外す指定で、加算は続く。
教材独自の `with_limits` は既定でブロック内だけの回数を測る。
公式モジュールの再検査で使う `--steps` はこの方式で宣言ごとの計算量を制限する。

### Nat.succ を一段増やすと何回増えるか

`def probe : Nat := Nat.succ Nat.zero` を新しいスレッドで検査する。
型がすでに Sort なら、もう一度弱頭簡約を呼ぶ必要はない。

| 検査する内容 | 回数 |
| --- | ---: |
| 宣言に書いた Nat の型を推論する | 1 |
| 適用式に入り、Nat.succ の型を推論する | 2 |
| Nat.zero の型を推論する | 1 |
| 引数の型と関数が受け取る型を比較する | 1 |
| 本体の型と宣言に書いた型を比較する | 1 |

合計は 6 回。適用式を一つ増やすと、適用式への入場、関数の型推論、引数の型比較で
3 回増える。この形の宣言では n 段で 3n + 3 回になる。
[比較試験](../tools/Limits.lean) は上限をちょうどその回数にした場合と
1 回少なくした場合を別スレッドで調べる。一般の式では簡約やキャッシュの使い方で
回数が変わり、すべての式で公式版と一致することは未確認である。

## 86. キャッシュから型を読んでも一回数える理由

`combine : Nat → Nat → Nat` を公理として登録し、
`combine (Nat.succ 0) (Nat.succ 0)` の型を調べる。
Ruby の配列では `app(app(combine, arg), arg)` という左結合の形になる。
左の適用を検査した時点で、二度目の `arg` の型はもう分かっている。

```mermaid
flowchart TD
  A["引数の型推論に入る"] --> B["深さの上限を確認"]
  B --> C["中断を確認しハートビートを加算"]
  C --> D{"この文脈で型を検査済みか"}
  D -->|初回| E["Nat.succ と 0 を検査"]
  E --> F["型 Nat を記録"]
  D -->|二度目| G["記録した Nat を読む"]
  F --> H["深さを一段戻す"]
  G --> H
  H --> I["関数の引数型と照合"]
```

[infer_chain](../lib/checker.rb) は右側に続く適用をループで処理する。
再帰呼び出しを省いた箇所でも、図の B と C に相当する `@budget.enter` を実行する。
キャッシュがあれば、その場で深さを戻す。計算回数は戻さない。
この手順で、宣言全体の検査は次の 12 回になる。

| 計算 | 回数 |
| --- | ---: |
| 宣言の型 Nat の検査 | 1 |
| 外側と内側の適用に入り、combine の型を読む | 3 |
| 初回の Nat.succ 0 の型推論と引数の照合 | 4 |
| combine の第一引数の照合 | 1 |
| 二度目の Nat.succ 0 の型を読む | 1 |
| combine の第二引数の照合と宣言の結果型の照合 | 2 |

公式の `Nat.add` には、引数の型に `borrowed` という注釈が付く。
型を比較するときにこの注釈を取り除く処理があるため、同じ例で関数だけを
`Nat.add` に替えると 17 回になる。[比較用の Ruby コード](../tools/limit_probe.rb)
は、教材の環境を分岐し、この例で使う引数型に公式と同じ注釈を付けている。
`MiniLean::Prelude` では、公式の型注釈を型に残しつつ、加算本体には教材用の再帰定義を使う。

## 87. 同じ式を共有しても、変数の型は文脈ごとに調べる

公式モジュールの出力では、同じ宣言の中で繰り返し現れる式に番号が付く。
ところが宣言が変わると番号はまた 0 から始まる。そこで Ruby 版では、
宣言内の番号と、宣言をまたいで共有する式を二つの表に分けている。

```mermaid
flowchart TD
  A["宣言 A の ref 1"] --> B["A の式の表"]
  C["宣言 B の ref 4"] --> D["B の式の表"]
  B --> V["共有する var 0"]
  D --> V
  V --> X["A の文脈 x は Nat"]
  V --> Y["B の文脈 y は Type"]
  X --> N["推論結果 Nat"]
  Y --> T["推論結果 Type"]
```

1. [ModuleNodes](../tools/module_nodes.rb) がファイルの位置を記録し、必要な宣言だけを読み直す。
   JSON の文字列は凍結し、何度も現れる定数名やタグを共有する。
2. [Signature](../tools/signature.rb) が宣言ごとの参照番号を式に戻す。
   宇宙引数のない定数、変数番号、数値レベルの Sort は再検査中の共通の表で探す。
   大きな証明全体をハッシュのキーにすると、共有部分を繰り返したどるため、
   この表に入れるのは子を持たない小さな式だけである。
3. [ComparisonCache](../lib/comparison_cache.rb) が型を覚えるときは、
   外側の束縛を参照する式のキーに文脈も含める。図の二つの結果は別々に保存される。

実験するには `ruby test/sharing_test.rb` を実行する。
`test_replay_shares_frozen_leaves_without_sharing_variable_types` は
同じ `var(0)` を本体に持つ二つの関数を一つのキャッシュで検査する。
変数の配列が同一でも、結果はそれぞれ `Nat → Nat` と `Type → Type` になる。

## 88. 型検査では拒否される定義を、簡約器が展開できる理由

型の別名 `ProbeTy := Nat` を `partial` または `unsafe` の定義として
登録してみよう。どちらも安全な宣言の型や本体に直接書くと拒否される。
では、登録済みの別名が何に展開されるかを調べるとどうなるか。

```mermaid
flowchart TD
  A["ProbeTy"] --> B{"どの操作を呼ぶか"}
  B --> C["kernel_check"]
  B --> D["kernel_whnf"]
  B --> E["kernel_is_def_eq? で Nat と比較"]
  C --> F["安全な式で参照できるか調べる"]
  F --> G["partial と unsafe は拒否"]
  D --> H["本体を展開して Nat を返す"]
  E --> I["比較に必要な型を読み、本体を展開"]
  I --> J["true"]
```

[公式版の実験](../tools/Safety.lean) と [Ruby 版](../tools/safety_probe.rb) は
それぞれ、型検査、弱頭簡約、等価性の判定の順で同じ定数を調べる。
比較の左右を入れ替えても結果は変わらない。

Ruby 版の [lookup](../lib/environment.rb) は、比較中に型だけを読む場合を
`infer_only` で区別する。[reduction_query](../lib/reduction.rb) は
単独の簡約中だけ本体を読めるようにし、成功しても例外が起きても元に戻す。
再帰する式の扱いは第112章で説明する。
比較の結果が true でも、その式を安全な宣言として登録できるとは限らない。
[回帰テスト](../test/safety_test.rb) では簡約の後で実際に登録を試し、
拒否された名前が環境に残っていないことまで確認する。

## 89. 一つの式に二つの誤りがあるとき

宇宙変数を宣言していない環境で、型として `Absent.{u}` を使うとする。
定数 `Absent` も宇宙変数 `u` も存在しない。公式のカーネルが最初に返す
エラーは `unknownConstant Absent` である。では、名前だけを直したらどうなるか。

```mermaid
flowchart TD
  A["式を型検査する"] --> B{"束縛の外を指す変数があるか"}
  B -->|はい| X["束縛されていない変数を報告"]
  B -->|いいえ| C{"参照した定数があるか"}
  C -->|いいえ| Y["unknownConstant"]
  C -->|はい| D{"宇宙引数の個数が合うか"}
  D -->|いいえ| Z["期待した個数と実際の個数を報告"]
  D -->|はい| E{"この宣言から参照できるか"}
  E -->|いいえ| S["安全性の違反を報告"]
  E -->|はい| F{"宇宙変数が宣言済みか"}
  F -->|いいえ| U["最初の未宣言の変数を報告"]
  F -->|はい| G["宇宙引数を型に代入"]
```

| 宣言内の式 | 最初に分かること |
| --- | --- |
| `Absent.{u}` | 定数が見つからない |
| `Nat.{u}` | Nat が受け取る宇宙引数は 0 個だが、1 個渡した |
| `List.{u}` | 必要な個数は 1 個で合っているが、u が未宣言 |

[lookup](../lib/environment.rb) は定数名と引数の個数を確認し、
`check_access` で安全性を検査してから `validate_level` を呼ぶ。
単独の `kernel_check` では宇宙変数の宣言を要求しないので、最後の例は
宣言の型を検査する場合と結果が変わる。

式の先頭に未知の定数があっても、引数が束縛の外を指す `#0` なら
そちらを先に報告する。[TermIndex](../lib/term_index.rb) は、式の外に必要な
束縛の個数を記録している。たとえば `#0` に必要な束縛は一つで、
`fun x => #0` は自分でその一つを供給する。式全体に必要な個数と現在の
文脈の長さを比べれば、個々の定数を調べる前にこの誤りが分かる。

`ruby tools/diagnostic_probe.rb` の ORDER 行で [公式版](../tools/Diagnostics.lean)
と照合できる。`unknownConstant` は種類と名前を、`other` は文字列全体を比較する。

### 等価性の判定中に型が必要になるとき

`#0` はいちばん近い束縛を指す番号です。式
`e = (fun x : Nat => 0) #0` では、引数の `#0` はラムダの外にあります。
外側に別の束縛がなければ、この番号には参照先がありません。
Ruby でこの不正な式を作り、比較する順序を変えてみましょう。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms
k = MiniLean::Prelude.new
zero = nat(0)
e = app(lam(const("Nat"), zero), var(0))
p k.kernel_is_def_eq?(zero, e)          # true
p k.kernel_is_def_eq_guarded?(e, zero)  # 例外を false に変換
p k.kernel_is_def_eq?(e, zero, [const("Nat")])  # true。外側に変数が一つある
```

```mermaid
flowchart TD
  A["等価性を調べる"] --> B{"同じ式か"}
  B -->|"e と e"| C["true"]
  B -->|異なる| D["左辺が証明かを調べるため、左辺の型を求める"]
  D -->|"左辺が e"| E["未束縛の #0 を見つけて例外"]
  D -->|"左辺が 0"| F["0 の型は Nat"]
  F --> G["右辺 e を簡約すると引数が消えて 0 になる"]
  G --> C
```

この違いは不正な入力で観察できます。比較が成功しても、入力の型が正しいとは
限りません。外部から受け取った式の検査には `kernel_check` を使います。
[known_type](../lib/reduction.rb) は型を求める時点で、式が必要とする束縛の数と
局所文脈の長さを比較します。関数の結果の型が引数に依存しない場合にも、
引数の中にある範囲外の番号を見逃さないためです。
[公式版との比較試験](../tools/Diagnostics.lean) の `SCOPEEQ` で結果を追えます。

### 右辺が Bool.true のときは何が変わるか

先ほどの例で、関数が返す値と比較相手を両方とも `Bool.true` に替えてみます。
通常の比較モードで右辺が `Bool.true` なら、左辺に局所変数がないときに限り、
型を調べる前に左辺を計算できます。これは命題を計算で証明するときの近道です。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms
k = MiniLean::Prelude.new
yes = const("Bool.true")
ignore = lam(const("Nat"), yes)
left = app(ignore, var(0))
p k.kernel_whnf(left)               # ["const", "Bool.true", []]
p k.kernel_is_def_eq?(left, yes)    # true
begin
  k.kernel_check(left)
rescue MiniLean::Error => error
  puts error.message
end
```

最後の行で例外になるのは、`#0` がどの変数も指していないからです。
この番号は公式版の局所変数 `fvar` には置き換わりません。
一方、ラムダの本体を比較するために束縛を開くと、その束縛を指す番号は
公式版では `fvar` になります。Ruby 版は番号を残したまま対応する文脈を持ちます。

```mermaid
flowchart TD
  A["局所文脈に変数が一つある"] --> B["部分式の中でさらにラムダを一つ通る"]
  B --> C["#0 は内側のラムダの引数"]
  B --> D["#1 は局所文脈の変数"]
  B --> E["#2 以上は範囲外"]
  D --> F["局所変数があるので通常の型推論へ"]
```

同じ部分式に `#1` と `#2` が混ざると、最大の番号だけでは `#1` を見落とします。
[TermIndex](../lib/term_index.rb) は、範囲外の番号が混ざる場合に
各変数の位置を調べます。内側の束縛を d 個通り、局所文脈に s 個の変数があれば、
局所文脈を指す番号 i の条件は `d ≤ i < d + s` です。
自然数演算を定義の展開より先に計算するかどうかも、この判定を使います。

## 90. 注釈は式の形に含め、変数は本体だけで数える

公式モジュールから読み込んだ `Nat.add` の引数には `borrowed` 注釈が付く。
[TermTable](../tools/TermTable.lean) は注釈付きの型と素の型に別々の番号を振る。
Ruby では `["mdata", 注釈, 本体]` という配列で表す。

```mermaid
flowchart TD
  A["注釈付きの Nat"] --> B["注釈 borrowed = true"]
  A --> C["本体 Nat"]
  B --> D["配列の形を識別する"]
  C --> D
  C --> E["必要な束縛数と自由変数の有無を調べる"]
  C --> F["型を推論する"]
```

[TermIndex](../lib/term_index.rb) は、注釈に変数のような配列が入っていても
それを変数として数えない。本体に束縛されていない変数がある場合は検査を拒否する。
[テスト](../test/context_test.rb) ではこの二つを同じ注釈で確かめる。
モジュールの取り込みでは注釈を第91節の形式で保持する。
単独の式の出力 `encodeTerm` も同じ形式で注釈を残す。

## 91. 注釈を読み戻せる形で記録する

Lean の注釈は名前と値のペアが並んだリストである。同じ名前が二度現れた場合、
Ruby の Hash に変換すると一方を失う。そこで外側のリストは配列のまま残し、
各値は Lean のコンストラクタ名をキーとする Hash で表す。

```mermaid
flowchart LR
  A["Lean の MData.entries"] --> B["ReplayMetadata.encode"]
  B --> C["JSON のペアの配列"]
  C --> D["Ruby の Signature が注釈を保持"]
  C --> E["ReplayMetadata.decode"]
  E --> F["Lean で元の値と比較"]
```

例えば自然数 3 は `{"ofNat":{"v":3}}`、整数 3 は `{"ofInt":{"v":3}}` として
区別できる。文字列、真偽値、名前、構文木にもそれぞれ固有のキーが付く。
名前の末尾が数値の 42 なら `num`、文字列の「42」なら `str` になる。

[Export.lean](../tools/Export.lean) の `roundTrip` は6種類の値を
JSON 文字列に変換し、読み戻した値と再出力した JSON の両方を比較する。
[Ruby のテスト](../test/sharing_test.rb) は重複キー、負の整数、80ビットを超える
自然数を含む注釈を取り込み、本体の型が変わらないことを確かめる。

### 単独の式で注釈を追う

[LetCases.lean](../tools/LetCases.lean) の metadata では、注釈付きの Nat を
T として `let x : T := 0; fun y : T => y` を検査する。

```mermaid
flowchart LR
  A["x の型 T"] --> B["値 0 の型と比較"]
  B --> C["注釈の内側は Nat なので一致"]
  D["y の型 T"] --> E["恒等関数の型を推論"]
  E --> F["T → T の両方に注釈が残る"]
```

[比較試験](../tools/upstream.rb) では入力と推論結果の両方で
`borrowed` が真であることを調べる。出力時に両方から注釈が消えてしまうと、
型だけを比較するテストではその欠落に気付けないためである。

## 92. 未解決の変数があっても型が分かる場合

Lean が式を組み立てている途中では、まだ決まらない値にメタ変数を置くことがある。
項そのものが未定の場合と、宇宙の高さだけが未定の場合を区別してみよう。

| Ruby の表現 | 意味 | 単独の型検査 |
| --- | --- | --- |
| `["mvar", "x"]` | 未解決の項 | エラー |
| `sort([:mvar, "u"])` | 高さが未解決の Sort | 高さを一つ上げた Sort |
| `sort(:u)` | パラメータ u を使った Sort | 高さを一つ上げた Sort |

`Sort u` の型は `Sort (succ u)` なので、具体的な高さが決まる前でも型は書ける。
ただし、宣言を登録するときは未解決の変数が残っていてはいけない。

```mermaid
flowchart TD
  A["Sort の高さが未解決"] --> B{"どの操作を呼ぶか"}
  B --> C["kernel_check で型を調べる"]
  C --> D["未解決の高さを succ で包む"]
  B --> E["add_decl_core で宣言を登録する"]
  E --> F["型と本体に残るメタ変数を探す"]
  F --> G["declHasMVars を返し、登録しない"]
```

[宣言の検査](../lib/diagnostics.rb) は Sort と定数の宇宙引数を調べ、
[Levels.has_mvar?](../lib/levels.rb) が succ、max、imax の内側までたどる。
同名のパラメータに値を代入してもメタ変数は変化しない。
[比較試験](../tools/Diagnostics.lean) の HOLE 行には、宣言の拒否と
単独の型検査の結果を順に表示する。拒否の確認には例外に含まれる宣言名と式も使う。

## 93. 三つの宇宙レベルをどちらからまとめるか

`a = max u v`、`b = succ w` と置く。どんな自然数を代入しても b は正なので、
`max a b` と `imax a b` は同じ数になる。ところが Lean 4.37.1 の
`Kernel.isDefEq` は、変数を残したままこの二つの Sort を比較すると false を返す。

```mermaid
flowchart TD
  A["max a b"] --> B["三項に分けて並べる"]
  B --> C["末尾から max v b を作る"]
  C --> D["max u (max v b)"]
  E["imax a b"] --> F["左右を別々に正規化"]
  F --> G["b が正なので max に変換"]
  G --> H["max (max u v) b"]
```

左の経路では [normalize_max](../lib/levels.rb) が `reverse_each` で末尾から
二項ずつ組み立てる。右の経路では最後に作った max をもう一度分解しない。
正規化を一度行った後の木が異なるので、カーネルの比較は成功しない。

[比較試験](../tools/Levels.lean) でこの差が現れたのは、w の代わりに
未解決の宇宙変数を使った場合だった。[回帰テスト](../test/diagnostic_test.rb) は
通常のパラメータでも同じ違いが現れることを確認する。

## 94. 共有された宇宙レベルを一度ずつ読む

次の Ruby コードでは、左右に同じ配列を置く。ループを一度回すたびに
配列は一つ増えるが、同じ場所を何度もたどると訪問回数は倍々に増える。

```ruby
require_relative "lib/prelude"
level = [:max, :v, :u]
80.times { level = [:max, level, level] }
p MiniLean::Levels.params(level)                     # [:v, :u]
p MiniLean::Levels.replace_level(level, u: 2, v: 3)  # 3
```

```mermaid
flowchart TD
  C["max B B"] -->|左| B["B = max A A"]
  C -->|右| B
  B -->|左| A["A = max v u"]
  B -->|右| A
  A --> V["v を 3 に置換"]
  A --> U["u を 2 に置換"]
```

[each_level](../lib/levels.rb) は、処理を待つ親を配列に残して子を先に調べる。
右の子、左の子の順で積むと、最後に積んだ左の子から取り出せる。
訪問済みの表には Ruby の `compare_by_identity` を使う。同じ配列かどうかを
判定するために配列の中身をたどり直す必要がない。

図ではまず A の結果が 3 になる。B は A の結果を二度読み、`max 3 3` を
計算すればよい。変数を含まない部分は元の形を維持する。
この走査をパラメータの列挙、未解決変数の検出、宇宙引数の代入に使う。

`max` の正規化でも共有が効く。上の B と同じ作り方で A を左右に置き、
その結果をまた左右に置く操作を 80 回繰り返すと、木としてたどった場合は
A が 2 の 80 乗回現れる。`components` は同じ配列を再び見つけたら飛ばす。
最大値は同じ候補を何回入れても変わらないからだ。右の子を先に積むと、
最後に積んだ左の子から取り出せる。`imax` は左右を入れ替えると意味が
変わるので、ここでは一つの候補として残す。

## 95. imax の右側から何が分かるか

`imax u v` は、結果の宇宙が `Prop` になる関数型に使う。
たとえば `∀ x : Nat, x = x` は、引数が型 `Nat` の値でも全体は命題だ。
右辺のレベルが 0 なら全体も 0 になる。左辺だけを見て正と判断すると、
この規則を壊してしまう。

```mermaid
flowchart TD
  A["normal で左右の正規形を求める"] --> B{"右辺 v は必ず正か"}
  B -->|はい| C["max u v を作る"]
  B -->|いいえ| D{"v は 0 か"}
  D -->|はい| E["0"]
  D -->|未確定| F{"u が 0、1、または v と同じか"}
  F -->|はい| G["v"]
  F -->|いいえ| H["imax u v のまま残す"]
```

左辺が 1 のときは、右辺が 0 なら結果は 0、正なら少なくとも 1 なので
`max 1 v = v`。どちらでも結果は右辺になる。

Ruby では `stack` に「子を調べる前の親」と「子の答えを待つ親」を積む。
`imax u (imax u v)` なら内側の答えが先に `results` に入り、外側がそれを読む。
内側に `imax` が残った時点で、その値が必ず正とは言えないことも分かる。
そのため外側で内側の右端まで何度もたどる必要はない。

深い配列では Ruby の `Array#==` 自体がスタックを使い切ることがある。
`same_tree?` は左右の対応する節を組にして積み、調べた組を記録する。
同じ左の節が異なる右の節と比較される場合もあるため、記録のキーには
両方のオブジェクト ID を使う。並べ替えにも同じ考え方を使う（第97章）。

## 96. フィールドの宇宙が収まるかを調べる

帰納型の構成子を検査するとき、結果が `Prop` の場合を除いて、フィールドの
宇宙が結果の宇宙以下であることを確認する。`Levels.leq?(a, b)` の引数は
小さい側、大きい側の順で、公式の `is_geq(b, a)` と逆になる。

たとえば `imax u v ≤ max u v` を調べよう。右の候補を一つずつ試すだけでは
判定できない。u が 1、v が 2 なら左辺は u より大きい。逆に u が 2、v が 1
なら左辺は v より大きい。そこで左の式を分け、右辺全体と比較する。

```mermaid
flowchart TD
  A["imax u v ≤ max u v"] --> B{"imax u v ≤ u"}
  B -->|確定できない| C{"imax u v ≤ v"}
  C -->|確定できない| D["左の imax を分ける"]
  D --> E{"u ≤ max u v"}
  E -->|成立| F{"v ≤ max u v"}
  F -->|成立| G["フィールドの宇宙は収まる"]
```

Ruby の `pending` は次に調べる比較を積む配列だ。`:or` は直前の比較が
失敗したときだけ、`:and` は成功したときだけ実行する。`:split_imax` は
図の D にあたり、右の二候補で決まらない場合に使う。正規化の結果は
この一回の判定中だけ共有する。右に深い `imax` の子へ進むたびに、同じ
部分を末端から計算し直す必要がなくなる。

比較試験では `tools/Levels.lean` が右端を v として `imax u` を 2,048 回
重ねた宇宙に帰納型を宣言する。公式カーネルは宇宙 v のフィールドを
受理し、宇宙 u のフィールドを拒否する。後者では v が 0 になれば
結果の宇宙も 0 になり、正の u が収まる保証がない。

## 97. max の候補を並べて重複を取り除く

第96章の `leq?` は、どの宇宙を代入しても大小関係を保証できるかを調べた。
一方、`compare_levels` が決めるのは、式を同じ形にそろえるための記述順だ。
たとえば変数 v を w より前に書いても、v の値が小さいとは限らない。

ここでは A を `imax u v`、B を `imax u w` とする。`A + 1` は
Ruby では `[:succ, a]` と表す。

```mermaid
flowchart TD
  R["max B (max A (A + 1))"] --> F["候補を取り出す　B, A, A + 1"]
  F --> S["基底を優先して並べる　A, A + 1, B"]
  S --> D["同じ基底では最後の候補を残す　A + 1, B"]
  D --> M["max (A + 1) B"]
```

`A + 1` と B を比べるとき、まず外側の加算分を脇に置く。どちらも
`imax` で左の子も同じ u なので、右の子 v と w で順序が決まる。
加算分を使うのは A と `A + 1` のように基底が一致した場合だけだ。
Ruby の配列をスタックとして使い、加算分、右の子、左の子の順に積むと、
取り出すときにこの優先順位になる。

深い配列をそのまま Hash のキーに使うと、Ruby がハッシュ値を求める際に
配列の奥までたどる。ここでは整列後に隣の基底だけを `same_tree?` で
比較する。別々に作った配列でも、中身が同じなら一つにまとめられる。

## 98. 多相定数を参照するときの宇宙引数

`Deep.{u} : Sort u → Sort u → Sort u` という定数を環境に登録したとする。
`Deep.{1}` を参照したとき、型検査器は登録済みの型から、今回の参照に
使う型を組み立てる。登録済みの型を上書きすると、次に `Deep.{2}` を
参照したときに u の位置が分からなくなる。

```mermaid
flowchart LR
  C["infer で Deep.{1} を参照"] --> L["lookup で u に 1 を対応させる"]
  L --> P["外側の pi"]
  P -->|引数| S["Sort u"]
  P -->|結果| Q["内側の pi"]
  Q -->|引数| S
  Q -->|結果| S
  S --> R["Sort 1 を一度だけ作る"]
```

図では三つの位置から同じ配列を参照している。`Levels.replace` は先に
末端の `Sort u` を処理し、元の配列をキーにして結果を `memo` に保存する。
次に内側の `pi`、最後に外側の `pi` を組み立てる。項の束縛を一つ通過しても
宇宙変数 u の意味は変わらないので、深さの異なる三か所で結果を共有できる。
定数に付いた宇宙引数も同様に置換する。注釈では本体だけが対象になる。

[テスト](../test/diagnostic_test.rb) の `test_infer_deep_polymorphic_constant`
では引数を 2 万個に増やし、別に組み立てた型と定義上等しいこと、
置換後にも共有が維持されること、元の変数が残ることを確かめる。

## 99. ラムダ式の中に引数を代入する

外側に変数 y があるとする。`(fun p => fun x => p) y` の答えは
`fun x => y` だ。Ruby では変数を「何個の束縛を飛び越えるか」で表す。
引数 y は適用の位置で `var(0)` だが、x の内側では `var(1)` になる。
番号を変えずに代入すると、結果が `fun x => x` に変わってしまう。

```mermaid
flowchart TD
  A["p の本体を調べる　深さ 0"] --> B["fun x => p"]
  B --> C["x の型　深さ 0"]
  B --> D["本体 p　深さ 1"]
  D --> E["var(1) の番号と深さが一致"]
  E --> F["引数 y の番号に深さ 1 を加える"]
  F --> G["fun x => var(1)"]
```

[VARIABLE_CHILDREN](../lib/terms.rb) の `lam` の行は
`[[1, 0], [2, 1]]` だ。配列の位置 1 にある型には束縛を増やさずに入り、
位置 2 の本体には一つ増やして入る。`let` も名前を使えるのは本体だけだ。
同じ配列を型と本体が共有していても答えが異なるので、`map_vars` は深さごとに
結果を保存する。子の答えがそろったら、変更のあった親だけを複製する。

等価判定では簡約に加えて型の取得も必要になる。[infer_chain](../lib/checker.rb)
は連続するラムダ式を外から順に読み、最後に内側から関数型を組み立てる。
通常の検査では各引数の型が正しいことを確かめる。検査済みの式を比較するときは
`infer_only: true` を渡し、ラムダ式の引数型を再利用する。
[公式比較試験](../tools/DefEq.lean) は 2,048 個の束縛の下にある p に
`True` を代入し、期待した関数との等しさを二つの API で調べる。

## 100. let を消しても同じ変数を指すには

次の式で、型を求める場合と関数の形が見えるまで計算する場合を比べよう。

```lean
let A : Type := Nat
let unused : Nat := 0
let B : Type := A
fun x : B => x
```

型を求めると、最後の関数の型は `B → B` になる。B の定義には A が
必要なので、両方を残す。途中の unused はどちらからも参照されない。
ただし、型検査では unused の値も宣言された型に合うか確かめる。

```mermaid
flowchart RL
  T["結果の型 B → B"] --> B["B の値 A"]
  B --> A["A の値 Nat"]
  U["unused の値 0"]
  style U stroke-dasharray: 5 5
```

[close_definitions](../lib/context.rb) は結果の型から矢印をたどり、
必要な定義に印を付ける。各定義は先に出た名前だけを使えるので、後ろから
一度ずつ調べればよい。Ruby の配列 `kept` には、先頭から残す定義の数を記録する。

| 読み終えた位置 | 先頭から残す個数 |
| --- | ---: |
| 開始時 | 0 |
| A | 1 |
| unused | 1 |
| B | 2 |

B の値から A を見ると、削除前は unused を一つ飛び越えるので `var(1)`。
削除後は直前の A を指す `var(0)` になる。これが `reindex_lets` の仕事だ。

一方、弱頭正規形を求める [core_lets](../lib/kernel_reduction.rb) は、
外側から一段ずつ本体に値を代入する。A を開くと B の値が Nat になる。
B を開くと `fun x : Nat => x` が得られる。途中結果の再利用は第151節で扱う。

## 101. 相互再帰の宣言で、どのエラーが先に出るか

カーネルの `mutualDefnDecl` は、先頭の定義に `unsafe` または `partial`
が指定されたグループを受け取る。ここで調べるのはカーネルに届く宣言だ。
Lean のソースに書いた `mutual` がそのままこの形式で渡されるとは限らない。

```mermaid
flowchart TD
  A["空でないことと先頭の安全性を確認"] --> B["次の定義の安全性と宇宙パラメータを照合"]
  B --> C["グループ内の名前の重複を確認"]
  C --> D["元の環境で名前と型を検査"]
  D -->|未検査の定義あり| B
  D -->|全員の型が確定| E["全員を仮登録"]
  E --> F["仮登録した環境で各本体を検査"]
  F -->|成功| G["新しい環境を返す"]
  F -->|失敗| H["仮登録を取り消す"]
```

たとえば一つ目の `Group.a` の本体に未知の定数 `Missing` があり、
二つ目も `Group.a` という名前だとする。二つ目の名前を調べる時点では、
まだ一つ目の本体を検査していない。したがって最初のエラーは名前の重複になる。
Ruby で名前をキーにした Hash に変換すると二つ目が一つ目を上書きするので、
[比較試験](../tools/safety_probe.rb) では宣言を配列に入れたまま渡す。

検査を省く `add_decl_without_checking` も図の最初の条件を確認する。
その後の型や本体の検査は行わないため、信頼済みの入力専用にする。

## 102. 帰納型の構成子名をいつ調べるか

Ruby の Hash では、同じキーに二度代入すると最初の値が消える。
宣言の重複そのものを検査するには、型と構成子の両方をペアの配列で渡せる。
次の例では、同じ型に同名の構成子を二つ書いている。

```ruby
include MiniLean::Terms
checker = MiniLean::Checker.new
ctor = ["shared", const("ProbeA")]
families = [["ProbeA", [sort(1), [ctor, ctor]]]]
checker.add_decl_core(:inductive, families: families)
# MiniLean::Error が発生し、メッセージは duplicate constructor name 'shared'
```

```mermaid
flowchart TD
  A["型と再帰子の名前を確認し、型を仮登録"] --> B["型ごとに空の seen を用意"]
  B --> C{"同じ型で既に見た構成子名か"}
  C -->|はい| D["other と重複した構成子名を返す"]
  C -->|いいえ| E["型を検査して pending に追加"]
  E -->|同じ型の次の構成子| C
  E -->|次の型| B
  E -->|全員の検査が終了| F["pending の順に名前を確認して登録"]
  F -->|別の型の構成子と衝突| G["alreadyDeclared と名前を返す"]
```

[check_constructors](../lib/inductive.rb) の `seen` は型ごとに作り直す。
一方、登録を待つ `pending` はグループで一つだけだ。別の型にも同名の
構成子があると、二つ目の登録時には一つ目の名前が環境にある。
このため、同じ名前の衝突でもエラーの種類が変わる。
どちらの失敗でも、途中まで登録した型や構成子は元の環境に残らない。

## 103. 共通パラメータを取り出す段階と照合する段階

二つの帰納型が共通パラメータを一つ持つとする。次の二つの式は、
計算するとどちらも `Nat → Type` になる。

```ruby
plain  = pi(const("Nat"), sort(1))
hidden = bind(sort(2), plain, var(0))  # let t : Type 1 := Nat → Type; t
```

ところが、最初の型にどちらを使うかで結果が変わる。公式カーネルが
入れ子の帰納型を処理する準備として、最初の型から共通パラメータを
取り出す時点では、まだ式を簡約しないからだ。

```mermaid
flowchart TD
  A{"最初の型の先頭に Π が見えるか"}
  A -->|hidden なら見えない| B["パラメータ数のエラー"]
  A -->|plain なら見える| C["共通の引数型 Nat を記録"]
  C --> D["各型を弱頭正規形にする"]
  D --> E["2 番目が hidden でも Π が見える"]
  E --> F["引数型を Nat と照合し、結果の宇宙を確認"]
```

[common_parameters](../lib/inductive.rb) は最初に `telescope` で共通部分を取り出す。
その後、各型の `open_params` に `family_header: true` を渡すと、引数を
一つ読むたびに `whnf` が働く。構成子の先頭の共通パラメータは準備段階で
読み取るため、このオプションを使わない。

[公式比較試験](../tools/Parameters.lean) では宣言を直接カーネルに渡す。
途中でエラボレータが式を書き換えると、この順序による違いを観察しにくいためだ。

### 相互宣言を入れ子に使うときは全員の型を見る

`First` と `Second` を共通パラメータが一つの相互帰納型として登録します。
次の例の `family` と `hidden` は、簡約すればどちらも `Type → Type` です。
二番目の型は登録時に簡約されるので、この相互宣言は受理されます。

```ruby
require_relative "lib/checker"
include MiniLean::Terms
k = MiniLean::Checker.new
t = sort(1)
family = pi(t, t)
hidden = bind(sort(2), t, family)
k.inductive({ "First" => [family, {}], "Second" => [hidden, {}] }, parameters: 1)

tree = const("Tree")
node = pi(app(const("First"), tree), tree)
begin
  k.inductive({ "Tree" => [t, { "Tree.node" => node }] })
rescue MiniLean::Error => error
  puts error.message
end
```

ここで `Tree.node : First Tree → Tree` を追加すると、
`invalid nested inductive datatype, ill-formed declaration` が返ります。
なぜ `Tree.node` に書かなかった `Second` が関係するのでしょうか。

```mermaid
flowchart TD
  A["First Tree を発見"] --> B["相互宣言をまとめて Tree 用に特殊化"]
  B --> C["First の型は Π から始まる"]
  C --> D["共通パラメータに Tree を代入"]
  D --> E{"Second の型も Π から始まるか"}
  E -->|"let の中に Π がある"| F["補助型を作れず Tree を拒否"]
  E -->|"Π の中に let がある"| G["代入後に補助型を検査"]
```

[specialize_signature](../lib/nested.rb) は共通パラメータの数だけ
先頭の Π をたどり、その後で引数を一括代入します。この段階では簡約を行いません。
上の例で `hidden = pi(t, bind(sort(2), t, t))` に替えると、先頭に Π が見えるため
`Tree` も登録できます。[公式比較試験](../tools/Parameters.lean) の
`nestedHeader` では、関数適用の中に Π がある場合も調べます。

### 補助型を元に戻したあと、なぜもう一度検査するのか

宇宙変数 `u` を一つ宣言する空の帰納型 `GhostBag.{u} : Type → Type` を考えます。
この型には構築子がなく、型の本体にも `u` は現れません。
`Tree.node : GhostBag Tree → Tree` の宇宙引数をうっかり省いても、
一時的な補助型だけを見ると間違いが分かりません。

```mermaid
flowchart TD
  A["GhostBag Tree を見つける"] --> B["与えられた宇宙引数を型に代入"]
  B --> C["共通パラメータに Tree を代入"]
  C --> D["補助型の型は Type なので検査を通る"]
  D --> E["補助型を取り除き、GhostBag Tree に戻す"]
  E --> F{"元の適用に宇宙引数が一つあるか"}
  F -->|いいえ| G["Tree と生成した再帰子を取り消す"]
  F -->|はい| H["安全性と宇宙変数、復元した型と計算規則を検査"]
```

[specialize_signature](../lib/nested.rb) は、対応が付く宇宙変数だけを置換します。
このとき `List.{u}` のように結果の宇宙が `u` に依存する型では、引数が足りないと
補助型に未宣言の `u` が残り、その時点で拒否されることがあります。
`GhostBag` では [restore_nested](../lib/nested.rb) が元の適用を
`infer(aux.instance)` に渡したときに初めて個数の誤りが分かります。
同じ箇所で、通常の宣言から `unsafe` な型を参照することも防ぎます。

[回帰テスト](../test/nested_test.rb) は検査に失敗した直後に、型、構築子、
再帰子が環境に残っていないことを確認します。次に宇宙引数を一つ渡し、
同じ名前で登録し直せることを確かめます。

### 復元後に二つの誤りが見つかるとき

構築子を持たない `BagA` を使い、二つのフィールドの中に
それぞれ未宣言の定数を入れてみます。

```text
OrderTree.node :
  BagA (AbsentA OrderTree) → BagA (AbsentB OrderTree) → OrderTree
```

補助型を作る順序と、元の適用を再検査する順序を追ってみましょう。

```mermaid
flowchart TD
  N["OrderTree.node"] --> A["先に作る _nested.BagA_1"]
  N --> B["次に作る _nested.BagA_2"]
  A --> X["下位32ビットは 2888553367"]
  B --> Y["下位32ビットは 2584300759"]
  X --> C["小さい方から検査"]
  Y --> C
  C --> E["二番目の AbsentB を報告して停止"]
```

公式カーネルは補助型の名前をキーにした `name_map` をたどります。
[NameOrder.key](../lib/name_order.rb) は Lean 4.37.1 の
[`quick_cmp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/util/name.h)
に合わせ、名前のハッシュの下位 32 ビットを比較します。同じ値なら根から
成分ごとに比較します。数値成分を文字列成分より先に並べます。

```ruby
require_relative "lib/name_order"
names = %w[_nested.BagA_1 _nested.BagA_2]
p names.sort_by { |name| MiniLean::NameOrder.key(name) }
# ["_nested.BagA_2", "_nested.BagA_1"]
```

二つ目を `_nested.BagB_2` に替えると、その値は 3515452648 となり、
先に `AbsentA` を報告します。この順序を使うのは復元後の適用の検査だけです。
補助再帰子 `rec_1`、`rec_2` の番号は補助型を作った順に対応します。

## 104. 再帰を許す条件と帰納法の仮定

構成子 `FieldTree.mk : Nat → F → FieldTree` の第2引数 F を変えてみよう。
分岐の引数は、まず構成子が受け取る二つの値だ。再帰先が分かるときには、
そこに帰納法の仮定が加わる。

| F | 通常の宣言 | unsafe 宣言 | 受理時の分岐の引数数 |
| --- | --- | --- | ---: |
| `Nat → FieldTree` | 受理 | 受理 | 3 |
| `FieldTree → Nat` | 拒否 | 受理 | 2 |
| `FieldWrapper FieldTree` | 拒否 | 受理 | 2 |
| `(fun _ : Type => Nat) FieldTree` | 受理 | 受理 | 2 |
| `Type` | 拒否 | 拒否 | — |

ここで `FieldWrapper : Type → Type` は本体のない公理とする。
最初の行では、関数 f に自然数 n を渡すと子の木 `f n` が手に入る。
従って分岐は `∀ n, motive (f n)` も受け取る。3 行目では、包まれた値から
子の木を取り出せるか分からないため、この仮定を作れない。

```mermaid
flowchart TD
  U["フィールドの宇宙を検査"] --> W["型の先頭を簡約"]
  W --> P{"通常の宣言か"}
  P -->|はい| C["関数の引数側に再帰があれば拒否"]
  P -->|unsafe| R{"戻り先は正しい再帰先か"}
  C --> R
  R -->|はい| H["帰納法の仮定を追加"]
  R -->|いいえ| N["通常の宣言で再帰が残れば拒否。それ以外は仮定なし"]
  H --> T["全フィールドの後で構成子の戻り型を確認"]
  N --> T
```

[analyze_branch](../lib/inductive.rb) はこの順序で調べる。第2引数が
`FieldTree → Nat` で構成子の戻り型まで間違っている場合、通常の宣言では
第2引数のエラーが先に出る。`unsafe` では戻り型のエラーが出る。
登録後も `unsafe` の型や再帰子を通常の証明から利用することはできない。

## 105. 再帰性の情報と引数注釈

構成子のフィールドが一つだけの型 T を考える。フィールドの型を
`outParam (Nat → T)` と書くと、関数を自然数に適用して子の木を取り出せる。
ところが公式版で T の情報を読むと、`isRec` は真、`isReflexive` は偽になる。
後者は、宣言に書かれた引数型の先頭が Π かどうかを調べるからだ。
この例の先頭は `outParam` の適用になっている。

```mermaid
flowchart TD
  A["構成子の引数型"] --> B["declared_domains に注釈ごと保存"]
  A --> C["引数注釈を外して fields に保存"]
  B --> D["T が現れるか → isRec"]
  B --> E["先頭が Π で T が現れるか → isReflexive"]
  C --> F["再帰先を調べて帰納法の仮定を組み立てる"]
```

| 宣言時の引数型 | isRec | isReflexive | 帰納法の仮定 |
| --- | --- | --- | --- |
| `Nat → T` | 真 | 真 | あり |
| `outParam (Nat → T)` | 真 | 偽 | あり |
| `optParam Nat ((fun _ : Type => 0) T)` | 真 | 偽 | なし |

最後の行では T が既定値にだけ現れる。注釈を外すとフィールドの型は
`Nat` になるので、再帰先はない。[Ruby のテスト](../test/positivity_test.rb)
では、宣言の情報と生成した再帰子の分岐の引数数を別々に確認している。

## 106. 証明からデータを作れる場合と K 規則

`Evidence : Nat → Prop` の唯一の構成子が自然数 x を受け取るとする。
戻り型が `Evidence x` なら、x は既に証明の型を見れば分かる。
一方、戻り型が常に `Evidence 0` なら、証明に隠れた x を取り出せると、
同じ命題の証明を区別できてしまう。

```mermaid
flowchart TD
  A["単独の帰納型、構成子は一つ"] --> B{"結果の宇宙は必ず正か"}
  B -->|はい| C["任意の宇宙へ除去できる"]
  B -->|未確定またはゼロ| D{"証明以外の全フィールドが添字に直接現れるか"}
  D -->|はい| C
  D -->|いいえ| E["除去先を Prop に制限"]
  A --> F{"結果の宇宙が必ずゼロで、フィールドがないか"}
  F -->|はい| G["K 規則の対象"]
  F -->|いいえ| H["K 規則の対象外"]
```

[small_elimination?](../lib/inductive.rb) が調べるのは、変数そのものが
添字の一つかどうかだ。`Evidence (Nat.succ x)` や
`Evidence ((fun y => y) x)` では、この条件を満たさない。

右側の K 規則は、証明が変数でも添字の一致を確認して簡約できる規則だ。
結果の宇宙が変数 w なら、w は 0 にも 1 にもなり得る。
そこで [Levels](../lib/levels.rb) は「必ず正」と「必ずゼロ」を別々に調べる。

| 宇宙 | positive? | zero? |
| --- | --- | --- |
| `imax w 1` | 真 | 偽 |
| `imax 1 w` | 偽 | 偽 |
| `imax w (max 0 0)` | 偽 | 真 |

[公式比較試験](../tools/Parameters.lean) では、再帰子の宇宙引数の個数と
K 規則のフラグを別々に読み取る。宇宙引数の個数には元の型の引数も含まれる。

## 107. K 規則が調べる添字はどこにあるか

`AtZero : Nat → Prop` の唯一の構成子を `AtZero.intro : AtZero 0` とする。
再帰子の分岐に 9 を渡したとき、証明 p の中身が見えなくても、型が
`AtZero 0` なら K 規則で 9 を返せる。公理として与えた
`p : AtZero 1` ではこの規則は使えない。

```mermaid
flowchart TD
  P["再帰子の対象 p"] --> T["p の型を求めて先頭を簡約"]
  T --> F{"対象の帰納型と一致するか"}
  F -->|はい| M{"証明の型の添字に未解決の式変数があるか"}
  M -->|いいえ| C["型から共通パラメータを取り出し、構成子に渡す"]
  M -->|はい| N["K 規則は使わず通常の簡約へ"]
  C --> E{"構成子の型と p の型が定義上等しいか"}
  E -->|はい| K["主引数を構成子に置き換える"]
  K --> R["通常の計算規則で唯一の分岐を適用"]
  F -->|いいえ| N
  E -->|いいえ| N
```

[比較試験](../tools/DefEq.lean) は添字と証明が食い違う入力も
`Kernel.whnf` に直接渡して、どちらの情報を読んでいるかを確かめる。
たとえば添字が 1 でも証明の型が `AtZero 0` なら簡約結果は 9 だ。
この適用を型検査すれば拒否される。簡約の成功だけで型の正しさは保証できない。

### 簡約すれば消える変数をどう扱うか

`?m` を、値がまだ決まっていない式変数とする。次の表は局所仮定として渡した
証明の型だけを変え、同じ再帰子を弱頭簡約した結果だ。

| 証明の型 | 結果 |
| --- | --- |
| `AtZero 0` | 9 |
| `AtZero ((fun _ => 0) 0)` | 9 |
| `AtZero ((fun _ => 0) ?m)` | 元の式のまま |
| `AtZero (let x := ?m; 0)` | 元の式のまま |

最後の二つも、添字を先に簡約すれば 0 になる。
[k_constructor](../lib/recursor.rb) は型の先頭に `AtZero` が見えた時点で、
添字を簡約する前にその中の式変数を探す。見つかれば構成子への置き換えを保留する。
このため、値を使わない関数の引数や `let` の値にある変数も判定に影響する。

Ruby では `args.drop(rec.parameters)` で共通引数を飛ばし、残る添字だけを走査する。
宇宙レベルの変数もこの走査の対象外だ。この例では局所文脈を直接与えて
簡約の挙動を調べている。未解決変数を含む宣言は環境への登録時に拒否される。

別の例として `ProofBox.mk : True → ProofBox` ではフィールドが一つあるので
K 規則の対象外だ。それでもデータへの除去が許される非再帰の構造体なので、
変数 p を `ProofBox.mk` にその射影を渡した形に展開できる。
[reduce_recursor](../lib/recursor.rb) はこの判定に `rec.large` と
`rec.family` を使い、構成子が直接見えた場合と同じ計算規則に射影を渡す。

## 108. 宇宙引数が足りない再帰子はどうなるか

次の式で `Nat.rec` に渡す宇宙引数だけを変えてみよう。
通常の引数は、結果の型を指定する関数、初期値、一段分の関数、対象の自然数の四つだ。

```ruby
n = const("Nat")
step = lam(n, lam(n, var(0)))
term = app(const("Nat.rec", 1), lam(n, n), nat(9), step, nat(0))
```

ここで `const("Nat.rec", 1)` の 1 は、結果の型 `Nat` が属する
`Sort 1` を指定している。対象が 0 なので、計算規則を適用できれば答えは 9 だ。

| 再帰子 | 型検査 | 弱頭簡約 |
| --- | --- | --- |
| `const("Nat.rec")` | 拒否 | 元の式 |
| `const("Nat.rec", 1)` | 受理 | `nat(9)` |
| `const("Nat.rec", 1, 0)` | 拒否 | 元の式 |

```mermaid
flowchart TD
  A["計算規則を選ぶ"] --> B{"宣言と宇宙引数の個数が一致するか"}
  B -->|いいえ| C["規則を適用せずに止まる"]
  B -->|はい| D["宇宙変数を置換し、分岐を適用する"]
```

[recursor_levels_match?](../lib/recursor.rb) は宣言の宇宙パラメータ数と
定数参照の宇宙引数数を比較する。Ruby の `zip` は長さが違っても動くため、
対応表を作る前の確認が必要になる。自然数の専用処理や K 規則のように、
対応表を作らず直接答えを返せる経路でも同じ確認を行う。

## 109. 商型の簡約で、余った引数はどこへ行くか

`Quot.lift` は、代表元を取り出して関数 f を適用する。f が関係を保つことを
示す証明は型検査で必要になるが、簡約時にその証明の中身を調べる必要はない。
`Quot.ind` では、同じ位置にある引数が代表元ごとの証明を与える。

```mermaid
flowchart TD
  A["商型の規則が登録済みか"] -->|はい| B["lift の第6引数、ind の第5引数を簡約"]
  B --> C{"Quot.mk に引数がちょうど三つあるか"}
  C -->|はい| D["第4引数 f に代表元 x を渡す"]
  D --> E["外側の追加引数を順に適用する"]
  C -->|いいえ| F["元の式を保つ"]
  A -->|いいえ| F
```

商の値を待っている部分適用を L、`Quot.mk α r x` を q と書く。

| 入力 | 結果 | 理由 |
| --- | --- | --- |
| `L q` | `f x` | 代表元が分かる |
| `(L q) y` | `(f x) y` | y は外側の適用に属する |
| `L (q y)` | 元の式 | `Quot.mk` に四つの引数が渡っている |

第108章の一般の再帰子と違い、商型の簡約では宇宙引数を数えない。
この違いを観察するため、[比較試験](../tools/Quotient.lean) は型の合わない
式も直接 `Kernel.whnf` に渡す。型検査で受理されることを示す試験とは区別する。
`ruby tools/quotient_probe.rb` で登録時の診断と簡約結果を比較できる。

## 110. 射影の列を内側から検査する

例として、唯一の構成子が同じ型の値を一つ取る型を考える。
ここではカーネルの射影を直接使う。値は公理として用意する。

```lean
inductive ProjectionLoop : Type where
  | mk : ProjectionLoop → ProjectionLoop
axiom loopValue : ProjectionLoop
```

Ruby の `proj("ProjectionLoop", 0, value)` は第1フィールドの射影だ。
この射影を何度繰り返しても型は `ProjectionLoop` になる。
一方、`loopValue` には展開できる本体がないので、弱頭簡約では
最初のフィールドの値すら取り出せない。

```mermaid
flowchart LR
  A["外側の射影"] -->|保留| B["内側の射影"]
  B -->|保留| C["loopValue"]
  C -->|型を推論| D["ProjectionLoop"]
  D -->|内側の型を確認| E["ProjectionLoop"]
  E -->|外側の型を確認| F["ProjectionLoop"]
```

[infer_chain](../lib/checker.rb) は射影を配列に積んでから、最後に
積んだ内側の射影から取り出す。対象の型を確認するたびに、同じ型の
構成子の何番目の引数かを調べる。途中で失敗したときは、その射影と対象を
エラーに記録する。簡約には [ComparisonCache](../lib/comparison_cache.rb)
を使い、深くなったところで内側の計算を先に済ませる。

対象が命題の証明なら、取り出せるのは証明だけだ。たとえば第1フィールドが
自然数 n、第2フィールドが `n = n` の証明なら、第2フィールドの型を
書くために禁止された n の射影が必要になる。そのため第2フィールドの射影も
拒否される。第2フィールドが独立な `0 = 0` の証明なら、この問題は起きない。

## 111. 注釈を何枚重ねても本体の型は変わらない

Lean の式には、補足情報を持たせる `Expr.mdata` がある。
Ruby では `["mdata", data, body]` と表す。型推論で必要なのは
位置 2 の本体だ。位置 1 の情報が式に似た配列でも、変数として扱わない。

```mermaid
flowchart TD
  A["左の式と右の式"] --> B{"両方の先頭が mdata か"}
  B -->|はい| C["両側とも本体へ一段進む"]
  C --> B
  B -->|いいえ| D["通常の等価判定に戻る"]
  D --> E["同じ数値 7 なら等しい"]
  D --> F["7 と 8 なら異なる"]
```

[under_metadata](../lib/reduction.rb) は型推論や簡約なら一つの式を、
等価判定なら二つの式をたどる。片方だけに注釈が残った場合には
通常の等価判定に戻り、必要な簡約を行う。元の配列には手を加えない。

ループに変えても、深さの制限を設定した検査では一段ずつ数える。
Ruby の `ensure` で開始時の深さに戻すため、途中で上限に達しても
次の検査に深さが持ち越されない。消費した計算の回数は戻さない。
[テスト](../test/context_test.rb) では上限で止まった直後に
同じ予算で数値 7 の型が求められることも確認している。

## 112. 長い別名の列と再帰

関数 A の本体が B、B の本体が C、C の本体が恒等関数なら、
`A 7` は 7 になる。途中で同じ名前に戻ることはない。
一方、A と B が互いを指すだけなら、展開しても関数の本体にたどり着けない。

```mermaid
flowchart LR
  subgraph finite["異なる名前を順に展開"]
    A["A 7"] --> B["B 7"] --> C["C 7"] --> I["恒等関数に 7 を適用"] --> R["7"]
  end
  subgraph cycle["循環する別名"]
    X["A 7"] --> Y["B 7"] --> X
  end
```

同じ関数が何度現れても、引数が異なれば計算は進んでいるかもしれない。
たとえば恒等関数なら `id (id 7)`、`id 7`、`7` の順に短くなる。
[whnf_core](../lib/kernel_reduction.rb) は `unsafe` や `partial` の定義を
展開するとき、引数を含む式全体の番号を記録する。
[lazy_delta](../lib/delta.rb) で二つの式を比較するときは、左右の番号を
組にする。同じループで同じ状態に戻ると循環を検出できる。

毎回引数が大きくなる無限再帰には、同じ状態が現れないことがある。
展開回数には既定の上限がないので、計算量を制限したい場合は
`k.with_limits(max_heartbeats: 5000) { k.kernel_whnf(term) }` のように指定する。
Ruby 版の計測単位は公式版と異なる。`mutual` に `delta_limit` を明示すると、
その宣言群の検査では制限対象の定義を最初に展開したときから数える。

[公式比較試験](../tools/Safety.lean) は異なる 10,001 個の名前を一つの
宣言群に入れ、最後の関数に 7 を渡して結果を調べる。さらに、同じ恒等関数を
10,002 回適用した式も 7 まで簡約できることを確認する。

## 113. 注釈の途中で見つけた型を再利用する

式に補足情報を付ける `mdata` を、ここでは `タグ(式)` と書く。
たとえば `a = タグ(タグ(Nat.succ 0))` とし、二引数の関数に
`タグ(a)` と `a` を順に渡す。最初の引数を調べる途中で、二番目の
引数も訪れている。Ruby の Hash にどの時点で型を記録すればよいだろうか。

```mermaid
flowchart TD
  A["第1引数 タグ(a)"] --> B["a を未検査の列に積む"]
  B --> C["内側のタグも積む"]
  C --> D["Nat.succ 0 の型が Nat と確定"]
  D --> E["内側から順に型 Nat を記録"]
  F["第2引数 a"] --> G["同じ文脈で a の型を検索"]
  E --> G
  G --> H["Nat を返す"]
```

[`infer_chain`](../lib/checker.rb) は降りる途中で検査済みの式に
出会うと、その型を使って折り返す。引数を逆順にしても同じ仕組みが働く。
型の推論が失敗した場合は、保留中の式に型を書き込まない。

[`polymorphic`](../lib/environment.rb) は宣言の型と本体を一つの
`with_comparisons` で囲む。たとえば恒等関数の宣言とラムダ式の両方に
`タグ(Nat)` が現れたとき、二度目の検査で最初の結果を使える。
[公式版との比較](../tools/Limits.lean) では、引数を入れ替えた二例と
恒等関数の例はいずれも最小予算が 15、両引数が同じ `a` の例は 14 になる。

## 114. 定理の検査で型を二度調べる理由

`P : Prop` がある環境に、定理 `P → P` と証明 `fun h : P => h` を
登録してみよう。はじめに `P → P` が型として正しいかを検査する。
次に定理として登録できるかを判定する。ここで必要なのは、その型の
宇宙レベルが正規化するとゼロになることだ。

```mermaid
flowchart TD
  A["定理の型 P → P"] --> B["universe で型を検査"]
  B --> C["known_sort で宇宙レベルを推論"]
  C --> D{"正規化すると 0 か"}
  D -->|いいえ| E["thmTypeIsNotProp"]
  D -->|はい| F["証明 fun h : P => h を検査"]
  B -.-> T["検査済みの型 @types"]
  C -.-> K["推論専用の型 @known"]
  F -.-> T
```

たとえば関数適用で、推論専用の経路は関数の型に引数を代入して
結果の型を求める。引数自体の型検査を省けるのは、入力の正しさが
すでに分かっているからだ。そこで [ComparisonCache](../lib/comparison_cache.rb)
は用途ごとに Hash を持つ。逆方向にも表を共有しないので、検査を終えた
直後の命題判定でも、公式版と同じように型をたどる。

[比較試験](../tools/Limits.lean) で `P` を `ProbeProp` とした例を
探してみよう。`proofId` の最小予算は 10、各 `P` に同じ注釈を
付けた `taggedProof` は 12 になる。各表で最初の注釈を一度ずつ
たどるためだ。同じ形の恒等関数を `Nat` 上の不透明な定義として
登録する `opaqueId` は注釈付きで 8 となり、命題判定を通らない。

もう一つ、`taggedType` と `twoDomains` を見比べよう。後者は外側に
引数を一つ増やしたので、宣言の型と本体を検査するときにそれぞれ
1 回ずつ増え、15 から 17 になる。[関数型の比較](../lib/reduction.rb)
では左右の引数型が構文上同じなら、その部分の定義的等価性を
再び調べずに次の引数へ進む。ここでは追加の予算を使わない。

## 115. 相互定義の検査でいつ表を作り直すか

`f` と `g` が互いを呼び出すとき、先に `f` の本体を調べると
`g` が見つからない。そこで [mutual](../lib/environment.rb) は
型を先に検査し、全員の名前を仮登録してから本体を調べる。

```mermaid
flowchart TD
  A["旧環境で f の型を検査"] --> B["同じ表で g の型を検査"]
  B --> C["型の検査に使った表を破棄"]
  C --> D["f と g を仮登録"]
  D --> E["新しい表で f の本体を検査"]
  E --> F["同じ表で g の本体を検査"]
  F --> G["両方成功すれば新環境を返す"]
  E -->|失敗| H["仮登録を取り消す"]
  F -->|失敗| H
```

[公式比較試験](../tools/Limits.lean) では表の効果を測るため、
全員に同じ注釈付きの型と恒等関数を与える。1 件で予算 9、2 件で
12、3 件で 15 になる。2 件目以降も型と本体の推論に各 1 回、
推論した型と宣言した型の比較に 1 回を使う。

同じ本体でも、宣言した型まで同じとは限らない。たとえば
`fun x : Nat => x` の型は `Nat → Nat` だ。2 件目だけが
`Nat → Bool` を要求すると、型の比較で失敗する。
[回帰テスト](../test/resource_test.rb) はこのとき最初の定義も
元の環境に残らないことを確かめる。

## 116. 関数型が見えたら簡約を止める

`fun f : Nat → Nat => f 0` を検査してみよう。関数適用 `f 0` の
引数を調べるには、まず `f` の型から引数型を取り出す。関数型を
表す `pi` が注釈に隠れていたら、[whnf](../lib/reduction.rb) が
外側の注釈を順に外す。この操作では関数の中身に踏み込まない。

```mermaid
flowchart TD
  A["f の型"] --> B{"外側が mdata か"}
  B -->|はい| C["注釈を一つ外す"]
  C --> B
  B -->|いいえ| D{"pi などの弱頭正規形か"}
  D -->|はい| E["そのまま返す"]
  D -->|いいえ| F{"簡約結果が表にあるか"}
  F -->|はい| G["結果を再利用"]
  F -->|いいえ| H["whnf_core で予算を使う"]
```

[公式比較試験](../tools/Limits.lean) では、関数型に付ける注釈が
0 個、1 個、2 個のとき、宣言全体の最小予算は順に 12、13、14 となる。
注釈を追加すると型推論でその分だけ予算を使う。関数型を取り出す
段階では同じ注釈をもう一度数えない。[計測処理](../lib/resources.rb)
が `whnf_core` の入口にあるのは、こうした早期終了や表からの
読み出しを区別するためだ。

## 117. 関数型が代入の後に現れる場合

前章の `f 0` をもう一度考えよう。今度は `f` の型を次の式で書く。

```lean
(fun (T U : Type) => T) (Nat → Nat) Nat
```

ラムダ式への引数の代入を β 簡約と呼ぶ。Ruby の配列で引数を
左から並べると、束縛変数の番号とは逆順になる。番号 0 がいちばん
内側の変数を指すためだ。

```mermaid
flowchart TD
  A["引数列 [Nat → Nat, Nat]"] --> B["連続する λ を 2 個読む"]
  B --> C["本体 T は var(1)"]
  C --> D["配列の位置は 2 − 1 − 1 = 0"]
  D --> E["代入結果 Nat → Nat"]
  E --> F["関数型を確認して停止"]
```

[`beta_apply`](../lib/delta.rb) がまとめて渡した引数を
[`substitute_many`](../lib/terms.rb) が必要な位置だけで使う。
本体に `var(0)` が出てこないので、簡約時に第 2 引数の値を
求める必要はない。宣言の型検査では両方の引数を検査する。

`let T := Nat → Nat; T` で値を代入する操作は ζ 簡約と呼ぶ。
どちらの簡約でも、代入後の式を調べる一段は予算に含まれる。
一方、同じ型の `f` に対して `f 0` と `f 1` を調べるときは、
二度目に簡約結果を再利用できる。[比較試験](../tools/Limits.lean)
の `reuseLetFn` と `reuseBetaFn` で、最小予算はそれぞれ 27 と 29 になる。

## 118. 大きなモジュールを依存順に読み直す

公式版が書き出した宣言の順序と、検査に必要な順序は異なる。
たとえば 1 行目の証明が 3 行目の定義に依存していれば、先に
3 行目を読む必要がある。[ModuleNodes](../tools/module_nodes.rb)
は最初の走査で、式の表を取り出すための位置と長さをバイト単位で記録する。
日本語の名前や改行を含む行でも、文字数への換算は不要だ。

```mermaid
flowchart TD
  A["1 行目の依存先を調べる"] --> B["3 行目の先頭へ移動"]
  B --> C["記録した長さだけ読み、内容を照合"]
  C -->|一致| D["定義を検査"]
  C -->|不一致| E["失敗を記録し、依存する証明を保留"]
  D --> F["同じファイルで 1 行目へ戻る"]
  F --> G["内容を照合し、証明を検査"]
```

[ModuleReplay#run](../tools/module_replay.rb) はファイルごとに
一つの読み取り用ハンドルを持つ。各行を読み直すたびに最初の走査で
記録したダイジェストと比較する。これで検査中の書き換えを検出できる。
途中で例外が起きても Ruby の `ensure` でハンドルを閉じる。
この照合は読み取りの一貫性を確認する処理で、証明自体の正しさは
復元した式をカーネルに渡して調べる。

## 119. 変数番号をずらさずに済む部分式を見分ける

`fun x => f x` を別のラムダ式の中に移すとき、内側の `x` は
引き続き同じラムダ式に束縛されている。外側に新しい変数が増えても
`x` の番号は 0 のままだ。ところが本体の `f x` だけを取り出して
新しい束縛の下へ移す場合は、元の `x` を指すように番号を 1 に変える。

```mermaid
flowchart TD
  A["同じ配列 f var(0)"] --> B{"通過した束縛の数"}
  B -->|"1 個以上"| C["番号 0 は内側で束縛済み"]
  B -->|"0 個"| D["番号 0 は外側を参照"]
  C --> E["元の配列を再利用"]
  D --> F["shift が 1 なら f var(1) を作る"]
```

[`shift`](../lib/terms.rb) がゼロ以外の量で部分式を調べ、
すべての子が元と同じオブジェクトなら、その深さでは変数番号を
変える必要がない。[TermIndex](../lib/term_index.rb) はこの深さを
弱参照の表に記録する。次に同じ部分式を同じ深さかそれ以上で
見つければ、子をたどる処理を省ける。浅い場所では改めて調べる。

通常の代入にはこの判定を使って記録することができない。
たとえば `var(0)` に同じ `var(0)` を代入しても結果は変わらないが、
外側の変数への参照は残る。[二つの回帰テスト](../test/sharing_test.rb)
で、束縛の深さと代入の種類をそれぞれ変えて確かめられる。

## 120. 定義を展開するときに共有できる部分

恒等関数 `identity.{u}` の本体を `fun (α : Sort u) (x : α) => x`
とする。最初の引数が `Nat` でも `Bool` でも、宇宙引数が同じ 1 なら
`Sort u` を `Sort 1` に置き換えたところまで共有できる。

```mermaid
flowchart TD
  A["identity.{1} Nat 3"] --> C["identity.{1} の本体"]
  B["identity.{1} Bool true"] --> C
  C --> D["Nat と 3 を代入して 3"]
  C --> E["Bool と true を代入して true"]
  F["identity.{2}"] --> G["Sort 2 を使う別の本体"]
```

[`lookup`](../lib/environment.rb) はアクセス権を確認し、展開回数を
記録してから表を参照する。表の有効範囲は一つの型検査器の中に限る。
再利用できるのは宇宙引数を代入した本体までで、通常の引数は
呼び出しごとに異なる。

### 再帰子が関数を返す場合

二つの値 `off` と `on` を持つ型 `Bit` を考える。
[whnf_core](../lib/kernel_reduction.rb) は次の順序で引数を扱う。

```text
Bit.rec motive first last off off on
                          └┬┘ └─┬──┘
                     分岐を選ぶ  残りの引数
                 → first off on
                 → off
```

主引数が変数なら分岐を選べない。引数を捨てず、適用全体を残す。
[テスト](../test/sharing_test.rb) では主引数を `on` にした場合と
変数にした場合も確認する。

### 大きな証明で予算を比較する

次の二つのコマンドは Lean 4.37.1 の文字列復号に関する同じ補助定理を使う。
公式版では登録済みの定理を別名で再検査する。Ruby 版では依存宣言も読み、
各宣言に個別の予算を与える。

```sh
lean tools/LossyBudget.lean
ruby tools/module_replay.rb Init.Data.String.Lemmas.Lossy --steps=950209 --only=_private.Init.Data.String.Lemmas.Lossy.0.String.fromUTF8Lossy_surrogate_append._proof_1_10
```

公式版では 950,208 回で時間切れになり、950,209 回で成功した。
第73章の Fiber による分割を使うと、Ruby 版も上限 950,209 回で
この証明を受理した。当初の消費量は 595,486 回で、第121章の
計算規則と関数部分の計測を反映すると 833,561 回になった。
第122章の自然数の計算規則も反映すると 844,516 回となった。
第123章の射影の処理を反映した測定では 844,500 回だった。
第124章の修正後は 958,028 回になった。上記の公式版の最小予算では
第124章の時点では時間切れになった。第125章で再測定した。予算を指定せずに証明自体の受理と
計算量を比較するには、第124章の計測ツールを使う。
Ruby 版で失敗した場合は `selected.json` の `failed` を調べる。
`blocked` は依存先の失敗によって検査に進めなかったことを示す。

## 121. 再帰子の計算規則を関数として読む

`Bool.rec` で、条件が偽なら `Nat`、真なら `Nat → Nat` を返す
型を作る。これを変数 `f` の型として、`f 0` を検査してみよう。
条件が真なら、再帰子の計算規則を使って関数型を取り出せる。

```mermaid
flowchart TD
  A["Bool.rec motive Nat (Nat → Nat) true"] --> B["主引数 true の型と値を調べる"]
  B --> C["true の規則を選択"]
  C --> D["規則の右辺 fun motive no yes => yes"]
  D --> E["motive、Nat、Nat → Nat を順に渡す"]
  E --> F["β 簡約で Nat → Nat を得る"]
  F --> G["f 0 の引数型と結果型は Nat"]
```

[再帰子の処理](../lib/recursor.rb) はモジュール検査時に右辺への
関数適用を組み立てる。[弱頭簡約](../lib/reduction.rb) がその式を
通常の関数と同じように処理する。こうすると、関数部分を調べる操作と
代入後の式を調べる操作の両方が計算量に入る。

[公式比較試験](../tools/Limits.lean) では、真と偽で分岐の内容を
入れ替え、どちらでも関数型が得られるようにした。最小予算は両方とも
49 だった。再帰子を二重にした例は 75、選択した関数型に注釈を付けた
例は 51 になる。`fun f => 0` と書いて引数を使わない例は 38 で済む。
引数の型が正しいことは検査するが、関数として使えるか調べる必要がないためだ。

## 122. 自然数のリテラルを帰納型の計算規則につなぐ

Ruby では自然数 3 を `["nat", 3]` と書ける。ところが帰納型の宣言から
作った `Nat.rec` の計算規則には `Nat.zero` と `Nat.succ` しか出てこない。
そこで [reduce_recursor](../lib/recursor.rb) は主引数を調べるときに、
数値から構成子を一段だけ取り出す。

```mermaid
flowchart TD
  A["Nat.rec motive base step n"] --> B["主引数 n の型と値を調べる"]
  B -->|0| C["Nat.zero の規則"]
  B -->|3| D["Nat.succ 2 の規則"]
  B -->|変数| E["適用全体を残す"]
  C --> F["base"]
  D --> G["step 2 (Nat.rec motive base step 2)"]
  G --> H{"step が再帰結果を使うか"}
  H -->|使う| I["必要になったところで 2 を調べる"]
  H -->|使わない| J["再帰呼び出しを評価せずに済む"]
```

たとえば直前の数を返す関数なら、初期値は 0、ステップは
`fun i _ => i` でよい。3 の分岐では `i` に 2 が入り、再帰結果は
使わない。[回帰テスト](../test/context_test.rb) は入力が
2 の 4096 乗でも、50 回の予算で直前の数を取り出せることを確認する。

一方、[公式比較試験](../tools/Limits.lean) の `carry` は
`fun i ih => ih` という形で、再帰結果をそのまま返す。初期値に関数型
`Nat → Nat` を渡し、その型の関数を 0 に適用する宣言を検査する。
主引数が数値 0、1、3 なら宣言全体の最小予算は順に 59、67、83 回。
数値 1 を `Nat.succ 0` と書いた場合は、適用の検査と簡約も必要になり
73 回になる。計算結果が等しくても、式の書き方で検査の手数は変わる。

## 123. 構造体から関数型を取り出す

構造体のフィールドを取り出す操作を射影という。たとえば
`holder.item.first` は二つの射影を組み合わせた式だ。
最初に `item` を取り出し、その結果から `first` を取り出す。
Ruby の配列ではフィールドを 0 から始まる番号で指定する。

```ruby
item = proj("ProbeHolder", 0, holder)
first = proj("ProbeTypes", 0, item)
second = proj("ProbeTypes", 1, item)
```

[比較試験](../tools/Limits.lean) では `first` と `second` に
型を格納する。下の図は両方を含む関数型を検査するときの流れを示す。

```mermaid
flowchart TD
  A["first の型を調べる"] --> B["holder の型は ProbeHolder"]
  B --> C["item の型 ProbeTypes を記録"]
  C --> D["0 番目のフィールドの型は Type"]
  E["second の型を調べる"] --> F["item の検査結果を検索"]
  C -.-> F
  F --> G["1 番目のフィールドの型は Type"]
```

[型推論](../lib/recursor.rb) は `item` の型を共有しても、番号と
フィールドの型は一つずつ確認する。たとえば二つ目のフィールドの型が
一つ目の値に依存する場合には、その値を表す射影を型に代入する。

さらに `f : holder.item.first` を 0 に適用するには、
`holder.item.first` の値が関数型かを調べる必要がある。
[簡約器](../lib/reduction.rb) は構成子の引数から該当する値を取り出し、
その式の先頭を調べる。`Nat → Nat` ならここで止まり、注釈が
付いていればその中へ進む。直接の射影と注釈付きの射影の例では、
この一段の違いが最小予算 26 回と 27 回の差に現れる。

## 124. 定義の展開と計算量を別々に測る

`ProbeFn i` は `Nat → Nat` を返し、`ProbeOuter i` は
`ProbeFn i` を呼ぶ。定義の名前をその本体に置き換える操作を
δ 簡約と呼ぶ。関数型を取り出すまでに何度名前を開くだろうか。

```mermaid
flowchart TD
  A["ProbeOuter 0"] -->|δ| B["(fun i => ProbeFn i) 0"]
  B -->|β| C["ProbeFn 0"]
  C -->|δ| D["(fun i => Nat → Nat) 0"]
  D -->|β| E["Nat → Nat"]
```

この図で名前を開くのは 2 回だが、検査に必要な予算には適用や引数の
検査も含まれる。[公式比較試験](../tools/Limits.lean) では、
`ProbeFn 0` を引数型に使った宣言は 18 回、`ProbeOuter 0` は
22 回、さらに別名を経由すると 24 回だった。[簡約器](../lib/reduction.rb)
は定義を開くたびに新しい式を調べる。一方、β 簡約で定数が現れたら、
その定数を調べた段をもう一度数えずに次の展開へ進む。

### どの定義で差が生じたかを調べる

リポジトリのルートから `ruby tools/lossy_probe.rb` を実行すると、
第120章の補助定理について、公式版の最小予算と Ruby 版の消費量、
さらに名前ごとの展開回数を比較する。依存宣言を先に検査し、
対象の定理だけを新しいスレッドで測る。公式版も診断用の環境を
初期化してから 1 回だけ再検査するため、二分探索の試行は集計に入らない。

同じ Lean の版で書き出した `tmp/Init.Data.String.Lemmas.Lossy/modules.jsonl`
があれば、`ruby tools/lossy_probe.rb --reuse` で再利用できる。
`HEARTBEATS` は総予算、`UNFOLD` は回数が違う定義、`MATCHED` は
展開回数が一致した名前の数を示す。どちらかの測定値に差が残れば
終了コードは 1 になる。証明そのものが拒否された場合は別途エラーを表示する。

第124章の時点で Lean 4.37.1 と比較すると、101 個の名前のうち 99 個で展開回数が
一致した。次の 2 個の差が総予算の差をどれだけ説明するかは未確認だ。

```text
HEARTBEATS Lean=950209 Ruby=958028
UNFOLD Bool.not Lean=2080 Ruby=96
UNFOLD Decidable.isTrue Lean=4161 Ruby=2114
MATCHED 99/101
```

## 125. 同じ枝に進むと、計算も共有されるか

[回帰テスト](../test/spine_reduction_test.rb) の `Bit` は、値が `off` と
`on` の二つだけの帰納型だ。`aliasOn` は `on` の別名で、`inner` は
自然数をそのまま返す関数とする。`choose` は `Bit.rec` に戻り値の型と
二つの枝を渡した式だ。最後の引数を渡すと枝が決まる。

```mermaid
flowchart TD
  A["① choose on"] --> B["on の枝を選ぶ"]
  C["② choose aliasOn"] --> D["aliasOn を開く"] --> B
  B --> E["式はどちらも inner 3"]
  E --> F["それぞれ inner を開いて 3 を得る"]
  F --> G["最初の式をキーに結果を保存"]
  H["③ choose on"] --> I["① の結果を再利用して 3 を返す"]
  G -.-> I
```

①と②では、途中の式が同じでも、計算を始めた式が違う。③は①と
同じ式なので、枝を選ぶ処理も省ける。診断に記録される展開は
`Bit.rec` と `inner` が各2回、`aliasOn` が1回になる。

[簡約の実装](../lib/kernel_reduction.rb) を読むときは、
[二つのキャッシュ](../lib/comparison_cache.rb) に何が残るかを追うとよい。

| 保存先 | 保存する結果 | この例での役割 |
| --- | --- | --- |
| `@core_heads` | β簡約や射影などで得た、次の定義を開く手前の式 | 再帰子の枝を選んだ直後は保存を飛ばす |
| `@heads` | 元の式を弱頭正規形まで簡約した結果 | ③で①の答えを返す |

Ruby の `result = yield` はブロックが返した値を受け取る。
`core_application` のブロック内で明示的に `return` すると、
メソッドを抜けるため、この書き込みが起きない。呼び出し元の
`whnf_core` は受け取った式の先頭を調べ、必要なら定義を開いて次の周回へ進む。

第124章の補助定理では101個すべての名前で展開回数が一致した。
展開の合計は両方とも142,502回だった。計算予算の比較は別に行う。
公式版の最小予算950,209に対して Ruby 版の消費量は950,173だった。
36の差があるため、予算の境界でも同じ判定になるとはいえない。

## 126. 型の別名はどちら側で開くか

`fun x : Nat => x` の型を推論すると `Nat → Nat` になる。ここで
`def ProbeArrow : Type := Nat → Nat` と宣言し、同じ関数に
`ProbeArrow` という型を指定してみよう。検査器は二つの型が
定義上等しいことをどう確かめるのだろうか。

```mermaid
flowchart TD
  A["推論型 Nat → Nat"] --> C{"両辺の構文が同じか"}
  B["宣言型 ProbeArrow"] --> C
  C -->|いいえ| D["開ける定義は右辺だけ"]
  D --> E["右辺を Nat → Nat に簡約"]
  E --> F["左辺を再利用して比較"]
  F --> G["一致"]
  C -->|はい| G
```

[lazy_delta](../lib/delta.rb) は最初に両辺を調べる。ループ内では
定義を開いた側だけを `core_child` に渡す。両辺が定義のときは
展開の優先度を比べる。同じ優先度なら両側を開く場合もある。
[公式版の試験](../tools/Limits.lean) と [Ruby 版](../tools/limit_probe.rb)
で宣言全体の最小予算を測ると次のようになった。

| 試験 | 宣言型 | Lean 4.37.1 | Ruby |
| --- | --- | ---: | ---: |
| compareArrow | `ProbeArrow` | 12 | 12 |
| compareAlias | `ProbeAlias 0` | 24 | 24 |
| compareConstant | `ProbeConstant 0` | 19 | 19 |

### 射影を途中で止める理由

`x.1` と `y.1` の比較で、先に `x` と `y` の一致を確認できれば、
大きなレコード全体の定義を開かずに済む。そこで最初の比較では
`cheap_proj` を有効にする。たとえば `seven := Box.mk 7` なら、
`(Box.mk 7).1` はすぐに 7 になるが、`seven.1` は一度そこで止まる。

この違いが [キャッシュ](../lib/comparison_cache.rb) の読み書きに影響する。
途中で止めた `seven.1` を保存すると、通常の簡約でも 7 に到達できない。
逆に通常の簡約で得た 7 は、次の比較でもそのまま使える。
[テスト](../test/spine_reduction_test.rb) の
`test_cheap_projection_cannot_hide_a_field_from_full_reduction` は、
同じ表を使ったままこの順序で結果を確かめている。

## 127. 同じ名前と型の x を区別する

第125章の証明では、32 × 64 通りの入力を調べていた。
計算予算の差が入力ごとに生じるなら、入力を減らすと差も縮むはずだ。
そこで [Lean の測定器](../tools/LossyBudget.lean) と
[Ruby の測定器](../tools/lossy_probe.rb) の両方で、補助定理の型と
証明に現れる上限のリテラル 32 と 64 を同時に置き換えた。
この置換は対象の補助定理専用で、依存宣言の中身は変更しない。

| 上限 | 公式版 | 修正前の Ruby 版 | 差 |
| --- | ---: | ---: | ---: |
| 0 × 0 | 514 | 478 | 36 |
| 1 × 1 | 3,123 | 3,087 | 36 |
| 4 × 8 | 19,433 | 19,397 | 36 |
| 32 × 64 | 950,209 | 950,173 | 36 |

入力がゼロでも差が残る。そこで、探索を始める前に型検査器が行う
仕事に注目しよう。[distinctLocals](../tools/Limits.lean) は、
二つのラムダ式に同じ部分式が現れる例だ。`combine` は自然数を
二つ受け取って自然数を返す定数とする。

```lean
combine
  ((fun x : Nat => Nat.succ x) 0)
  ((fun x : Nat => combine (Nat.succ x) (Nat.succ x)) 0)
```

```mermaid
flowchart TD
  A["左の λ を開く"] --> L["文脈 A の x"]
  B["右の λ を開く"] --> R["文脈 B の x"]
  L --> C["Nat.succ #0 と A で型を保存"]
  R --> D["1 回目は Nat.succ #0 と B で型を保存"]
  R --> E["2 回目は同じ B から型を再利用"]
  D -.-> E
```

どちらも内側から数えて 0 番目の変数なので、式の形は同じになる。
Lean は束縛を開くたびに新しい局所変数を作る。Ruby で
`[nat_type] == [nat_type]` が真になることを利用して文脈を共有すると、
右側の最初の検査まで省いてしまう。実測値は公式版が 31、旧実装が 28 だった。

[TermIndex#context_id](../lib/term_index.rb) は、文脈の配列そのものに
番号を割り当てる。`ObjectSpace::WeakMap` は配列の同一性でキーを識別し、
使い終わった文脈の回収も妨げない。外の変数を使わない式には文脈番号が
不要なので、左右に現れる定数 `Nat.succ` 自体は引き続き共有できる。

小さい 7 例は `ruby tools/lossy_probe.rb --small` で比較できる。
書き出したモジュールがあれば `--reuse` を追加する。`--small` を外すと
元の 32 × 64 の証明だけを測る。各例で予算と名前別の展開回数を比較し、
一つでも異なると終了コード 1 を返す。

修正後は小さい 7 例と元の証明のすべてで両方の測定値が一致した。
元の証明での出力を示す。

```text
BOUNDS 32 64
HEARTBEATS Lean=950209 Ruby=950209
MATCHED 101/101
```

Lean 側は二分探索で求めた最小予算、Ruby 側は上限を設けずに数えた
消費量だ。この結果だけでは、すべての証明で同じ予算になるとはいえない。

## 128. 関数を λ 式にそろえて比較する

`f : Nat → Nat` と `fun x => f x` は同じ入力に同じ結果を返す。
Lean のカーネルはこの形の違いを **関数の η 展開** で取り除く。
ここで使うのは、任意の二つの関数について各点での等しさから等式を
導く関数外延性の定理とは別の、定義的等価性の判定規則だ。

```mermaid
flowchart TD
  A["f と fun x => f x"] --> B{"片方だけが λ 式か"}
  B -->|はい| C["f の型を推論し、先頭を簡約"]
  C --> D{"Π 型が見えたか"}
  D -->|はい| E["型から引数を取り出し fun y => f y を作る"]
  E --> F{"通常の等価性判定で二つの λ 式が一致するか"}
  F -->|はい| G["成功"]
  B -->|いいえ| H["構造体などの比較規則へ"]
  D -->|いいえ| H
  F -->|いいえ| H
```

[eta_equal?](../lib/reduction.rb) は関数の型から引数の型、名前、
暗黙引数の指定を引き継ぐ。Ruby の `shift(fn, 1)` は、新しい引数が
変数番号 0 を使うために必要だ。たとえば、外側の関数 `f` がもともと
`#0` なら、展開後の本体は `#1 #0` になる。`#0 #0` と書いてしまうと、
新しい引数をそれ自身に適用する意味になる。

[依存型のテスト](../test/checker_test.rb) では、さらに一段進めて
`f : {A : Type} → A → A` を扱う。`fun A x => f A x` の本体では
`f` が `#2`、`A` が `#1`、`x` が `#0` になる。型が同じでも
`fun A x => x` とは一般には一致しないことも確かめる。

### 展開の順序が予算に与える影響

[公式版の試験](../tools/Limits.lean) では関数を添字とする型
`ProbeOn : (Nat → Nat) → Type` を用意した。宣言の値から推論した型と
指定した型を比較するとき、添字の片方だけが λ 式になるようにしている。

| 試験 | 推論した型の添字 | 指定した型の添字 | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | --- | --- | ---: | ---: | ---: |
| etaRight | `f` | `fun x => f x` | 36 | 34 | 34 |
| etaLeft | `fun x => f x` | `f` | 33 | 31 | 31 |

数値は宣言全体の検査に必要な予算なので、左右で異なる。旧実装は
関数を展開する前に単元型かどうかまで調べ、引数の型と本体を個別に
比較していた。修正後は先に λ 式を組み立て、既存の比較処理に渡す。
そこで一致すれば、単元型の検査には進まない。

## 129. 別名を経由した射影を比較する

二つのフィールドを持つ構造体を考える。`point` は値をまだ知らない
座標で、`aliasPoint` はその別名だ。`aliasPoint.x` と `point.x` が
同じだと判断するのに、座標の数値を知る必要はない。

```mermaid
flowchart TD
  A["aliasPoint.x と point.x"] --> B{"構造体名とフィールド番号が一致するか"}
  B -->|はい| C["射影の対象 aliasPoint と point を取り出す"]
  C --> D["aliasPoint を一段開く"]
  D --> E{"対象が一致するか"}
  E -->|はい| F["同じ値から同じフィールドを取り出すので成功"]
  E -->|いいえ| G["両方の構築子が見えれば選んだフィールドを比較"]
  B -->|いいえ| H["通常の簡約と比較を続ける"]
```

[matching_projections?](../lib/delta.rb) は、射影の対象に対して
`unfold_pair` を直接呼ぶ。対象の比較では、通常の `lazy_delta` の
入口で行う左右の簡約を繰り返さない。一方、片側だけに開ける定義があり、
もう一方が射影から始まる場合は `projected_call` で射影を含む式全体を
簡約する。取り出したフィールドが関数なら、その引数も一緒に扱える。

[回帰テスト](../test/diagnostic_test.rb) は、同じ点の別の座標や、
別の点の同じ座標を、根拠なく同一視しないことも確認する。
フィールド番号が異なっていても、実際に両方を計算して同じ値が得られれば
比較は成功し得る。

[予算の比較試験](../tools/Limits.lean) では、フィールドに型を入れられる
`ProbeTypes` を使う。たとえば `fieldAlias` では、値の型として宣言された
`probePair.first` と、別名 `pairAlias` から直接取り出した第1フィールドを比べる。

| 試験 | 比べるもの | Lean 4.37.1 | Ruby |
| --- | --- | ---: | ---: |
| pairEta | 元の値と、両フィールドから組み直した値を添字に持つ型 | 44 | 44 |
| pairAlias | 元の値と別名を添字に持つ型 | 24 | 24 |
| fieldAlias | 射影関数の適用と別名への直接の射影 | 21 | 21 |

## 130. 文字の妥当性を証明する

Ruby の `Integer#chr` で文字に変換できても、Lean の `Char.mk` に渡すには
もう一つ、値が有効な Unicode スカラー値であるという証拠が要る。
[教材用の定義](../lib/fixed_width.rb) でも公式版と同じく、次の命題を使う。

```lean
example (n : Nat) : n.isValidChar ↔
    n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000) := Iff.rfl
```

### 分岐の中で証明を使う

[ScalarLogic](../lib/scalar_logic.rb) では自然数の比較から複合命題の判定を作る。
Ruby で条件を評価してしまうと、まだ値が分からない変数について証明を作れない。
そこで `split_decision` は各枝を Ruby のラムダで受け取り、
Lean の証明を引数に取る関数に変換する。

| 命題 | 真のときに渡す証明 | 偽のときに渡す証明 |
| --- | --- | --- |
| p ∧ q | 二つの証明を And.intro で組にする | 組から片方を取り出して反例と矛盾させる |
| p ∨ q | 成立した側を Or.inl または Or.inr で示す | Or.elim で場合分けし、どちらからも矛盾を導く |

`Char.ofNat` の `dite` は、有効な場合に限って `Char.ofNatAux n h` を呼ぶ。
先に 32 ビットに縮めると、`2^32 + 65` が 65 になって文字 A に化ける。
自然数の段階で検査するので、この入力に対しては NUL が返る。

[負例](../test/fixed_width_test.rb) では 0xE000 が有効である証明を
サロゲートの 0xD800 に流用しようとして拒否される。0xE000 自身にも
`true = true` だけを渡すことはできない。必要な型は論理和だからだ。

`ruby tools/utf8_probe.rb` で、境界を含む15例の符号化結果と、
文字列リテラルから取り出した UTF-8 妥当性の証明を比較できる。

教材用の初期宣言は標準の自然数サイズ上限で検査する。ゼロの妥当性を
調べる際にも、固定幅整数の表現に現れる `2^32` を計算するためだ。
初期化後は [指定したサイズ上限](../test/nat_size_test.rb) が適用される。

### 公式の型で文字を組み立てる

ここからは `ruby tools/checked_char.rb` で
Lean 4.37.1 の Init.Prelude から依存宣言を読み込み、教材の初期環境に登録した
[文字変換の定義](../lib/char_terms.rb) を再検査する。公式の `Nat.isValidChar n` は
二つの区間のどちらかに入るという命題だ。図の数値はすべて16進数で示す。

```mermaid
flowchart TD
  D["dite で n の妥当性を判定"] -->|有効| H["h を受け取る"]
  D -->|無効| Z["0 と 0 が有効である証明を使う"]
  H --> L["左の証明 n < D800"]
  H --> R["右の証明 DFFF < n かつ n < 110000"]
  R --> A["And.right で n < 110000 を取り出す"]
  A --> B["Nat.lt_trans で n < 100000000 を導く"]
  L --> B
  B --> U["BitVec.ofNatLT で値を変えずに32ビットに格納"]
  U --> C["Char.mk に値と元の証明 h を渡す"]
  Z --> P["同じ pack で NUL を作る"]
```

たとえば `n = 0xE000` は右の区間の最初の値だ。
`fits_uint32` は上限だけを使い、`n < 0x110000 < 2^32` を示す。
一方、`Char.mk` には下限も必要なので、両方を含む元の証明 `h` を残しておく。
`BitVec.ofNatLT` に格納した値を取り出すと定義上 `n` に戻るため、
同じ証明をそのまま渡せる。

[検査コード](../tools/checked_char.rb) は判定条件、証明付きの構築、無効な入力を
含む変換の順で、Ruby が組み立てた関数と公式の関数を比較する。
証明項の構文が異なっても、同じ命題の証明は証明無関係性によって等しい。
その前に各関数を定義として登録し、証明が要求された型を持つかを検査する。
試しに `0xD800 < 0xD800` を証明しようとすると、判定は false になる。
`true = true` の反射律を渡すと型が合わず、定理は環境に追加されない。

## 131. 剰余がビット幅に収まる証明を検査する

幅 8 の整数に 259 を入れると 3 になる。Ruby で `259 % 256` を
計算すれば値は得られるが、`Fin.mk` が要求するのは値と範囲の証明の組だ。
幅を `w`、入力を `x` としたまま、すべての場合を一度に証明しよう。

```mermaid
flowchart TD
  A["Nat.zero_lt_succ 1"] --> B["0 < 2"]
  B --> C["Nat.pow_pos で 0 < 2^w"]
  C --> D["Nat.mod_lt で x % 2^w < 2^w"]
  D --> E["Fin.mk に値と証明を渡す"]
  F["x % 2^w"] --> E
  E --> G["BitVec.ofFin で BitVec w を作る"]
```

幅が 0 でも法は 1 なので、同じ証明が使える。結果は常に 0 だ。
[BitVecTerms.proof](../lib/bitvec_terms.rb) の `lambda_of` は
幅と入力を受け取る証明項を作る。Ruby からカーネルの式を直接作るため、
Lean が通常は補う暗黙引数の 2 や `w` も明示する。

### どこまで検査したか

リポジトリのルートで Lean 4.37.1 を使って次を実行する。

```sh
ruby tools/checked_bitvec.rb
```

[CheckedBitVec.build](../tools/checked_bitvec.rb) は空の環境に
`Init.Prelude` の必要な宣言だけを依存順に登録する。今回の測定では
207 件を検査し、42 件を生成した。依存先が一つでも公理扱いになれば
この検査は失敗する。最後に `MiniLean.modPowBound` を証明付きの定理として
登録し、これを使う `MiniLean.ofNat` を型検査する。

検査では、Ruby で組み立てた関数と公式の `BitVec.ofNat` を引数なしで
比較する。さらに幅 0、1、8、16、32、64 について、入力が 0、上限の直前、
上限、上限を 3 超える場合を調べる。負例では `Nat.pow_pos` だけを
証明として渡す。べき乗の正値性だけでは剰余の不等式を示せないため、
型の不一致で拒否され、環境にも定理が残らない。

Lean をインストールせずに動く `MiniLean::Prelude.new` は、引き続き
この補題を公理として持つ。二つの環境は [同じ命題と変換処理](../lib/bitvec_terms.rb)
を使うが、証明を検査した結果を別の環境に移してはいない。

## 132. 簡約した直後に等価性を判定し直す

次の二つの型は、どちらも `Nat → Nat` と定義的に等しい。

```lean
def ProbeNat : Type := Nat
def ProbeNamedArrow : Type := ProbeNat → ProbeNat

example : ProbeNamedArrow := fun (x : Nat) => x
example : (fun T : Type => T) (ProbeNat → ProbeNat) := fun (x : Nat) => x
```

上の例では定義を開くと、下の例では引数を代入すると、右辺から推論した
`Nat → Nat` と比較できる形になる。この時点で両方とも Π 型だ。
関数の入力型と戻り値の型を順に調べればよい。

```mermaid
flowchart TD
  A["比較する二つの式"] --> B{"構文が同じか、この文脈で比較に成功したか"}
  B -->|はい| C["true"]
  B -->|いいえ| D{"quick_compare の結果"}
  D -->|true| C
  D -->|false| E["false"]
  D -->|nil| F["ほかの規則を試す"]
  F -->|定義を開いた| B
  F -->|これ以上開けない| G["関数適用や η 展開などの比較へ"]
```

[quick_compare](../lib/reduction.rb) で重要なのは `false` と `nil` を
区別する点だ。`Nat → Nat` と `Nat → Bool` のように戻り値が違えば、
その時点で `false` が確定する。まだ片側が別名なら `nil` で判定を保留する。
Ruby の `return quick if quick` では `false` も通過してしまうため、
`return quick unless quick.nil?` と書いている。

[unfold_pair](../lib/delta.rb) は定義を開くたびにこの判定に戻る。
[known_equal?](../lib/comparison_cache.rb) は既存の成功記録を読むだけで、
未判定の式を表に追加しない。[回帰テスト](../test/delta_test.rb) では
入力だけ、または戻り値だけを変えた場合も、左右を入れ替えて検査する。

| 宣言全体の計算予算 | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | ---: | ---: | ---: |
| namedArrow（定義を展開） | 20 | 19 | 19 |
| betaNamedArrow（引数を代入） | 28 | 27 | 27 |

### 第127章の再測定

第127章の測定後に射影などの比較処理を変更したため、同じ証明を再測定した。
上限 0 × 0 で公式版 514、Ruby 版 515、32 × 64 では公式版 950,209、
Ruby 版 950,210 だった。定義ごとの展開回数は一致している。
第132章の修正前の 0 × 0 は Ruby 版 516 だったので差は 2 から 1 に縮まった。
この時点で `ruby tools/lossy_probe.rb` は予算の不一致で終了コード 1 を返した。
第133章で原因を切り分け、再測定した。

## 133. 内側の関数から外側の変数を使う

第127章では、別々の関数が導入する同名の変数を区別した。今回は
一つの変数が複数の文脈に登場する場合を考える。

```lean
fun x : Nat => combine (Nat.succ x) ((fun y : Nat => Nat.succ x) 0)
```

二つの `Nat.succ x` は同じ式だ。Lean は束縛を開くときに作った局所変数を
そのまま使える。Ruby 版では、内側の関数に入ると変数番号が変わる。

```mermaid
flowchart TD
  A["外側の文脈 x"] --> B["Nat.succ #0 の型を保存"]
  A --> C["内側の文脈 y, x"]
  C --> D["Nat.succ #1 を検索"]
  D --> E{"この式は y を使うか"}
  E -->|使わない| F["親に戻して Nat.succ #0 を検索"]
  F --> B
  E -->|使う| G["内側の文脈で検査"]
```

[lookup_type](../lib/comparison_cache.rb) は式が参照する最も近い局所変数を
調べ、使わない束縛だけを飛ばす。親子関係は束縛を開いたときに記録する。
文脈の配列の中身が似ているだけでは、親子とは判断しない。

### 保存した型にも変数がある

型が変数に依存するときは、式だけをずらすと誤った型を返してしまう。
[テスト](../test/comparison_cache_test.rb) では `A : Type`、`x : A`、
`y : Nat` の順に変数を導入して、内側から外側、外側から内側の両方向を確かめる。

| 文脈（内側から） | x | x の型 A |
| --- | --- | --- |
| x, A | #0 | #1 |
| y, x, A | #1 | #2 |

内側で得た型 `#2` を親に保存するときは 1 を引く。内側で読み出すときは
1 を足す。式の中にさらに λ がある場合、[shift](../lib/terms.rb) は
その λ 自身が束縛する変数の番号を保つ。

### 差が相殺されていた例

第132章で残った 1 回の差は、二つの異なる処理から生じていた。
入力を 0 × 0 にした証明を分けると、判定手続きの定義で Ruby 版は
379 回、公式版は 377 回だった。一方、射影と定数の比較では Ruby 版が
反対側の式の確認を省いていた。[射影の処理](../lib/delta.rb) では
両辺を調べ、どちらかが変わったときに新しい組で比較を再開する。

| [比較試験](../tools/Limits.lean) | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | ---: | ---: | ---: |
| outerReuse（外側の変数） | 24 | 21 | 21 |
| renamed（引数名だけが異なる関数） | 25 | 17 | 17 |
| fieldNat（射影と定数） | 17 | 18 | 18 |

親子関係は型推論中に λ を開くときだけでなく、等価性判定で二つの
Π 型を比較するときにも記録する。後者を省くと、上限 0 × 0 の証明で
Ruby 版は 516 回、公式版は 514 回になる。両方を記録した結果、
`ruby tools/lossy_probe.rb --reuse --small` の 7 例すべてで一致した。
元の 32 × 64 の証明でも双方 950,209 回となり、101 個の名前ごとの
展開回数が一致した。

## 134. let の名前を変えても型を再利用できる理由

次の二つの式を同じ宣言の中で検査するとき、二度目の型推論では
最初の結果を使える。どちらの本体も、直前に導入した値を参照している。

```ruby
body = app(const("Nat.succ"), var(0))
left  = bind(n, nat(1), body, name: "x")
right = bind(n, nat(1), body, name: "y")
```

Ruby の配列としては `left != right` になる。
[TermIndex#alpha_parts](../lib/term_index.rb) は、推論と簡約で使う番号を
割り当てるときに限って、末尾の表示名を取り除く。

```mermaid
flowchart TD
  X["let x := 1 で succ #0"] --> K["型、値 1、本体、nondep の組"]
  Y["let y := 1 で succ #0"] --> K
  K --> T["保存済みの Nat を利用"]
  Z["let y := 0 で succ #0"] --> D["値が違うので別のキー"]
  N["nondep が true"] --> E["フラグが違うので別のキー"]
```

名前を除くのは、式が正しい形式を持つときだけだ。たとえば名前の位置に
整数がある入力を、検査済みの式と同じキーに変換してしまうと、
不正な入力がキャッシュを経由して型検査を通り抜ける。
[回帰テスト](../test/comparison_cache_test.rb) では、この場合に保存済みの型が
見つからないことと、元の構文比較では名前の違いが残ることを確かめている。

[公式カーネルでの比較](../tools/Limits.lean) では、値の 1 を
`Nat.succ 0` として組み立て、二つの式を同じ関数の引数に渡した。
以下は宣言全体の検査に必要な予算だ。

| 試験 | 変更点 | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | --- | ---: | ---: | ---: |
| renamedLet | let の名前だけ | 26 | 19 | 19 |
| nondepLet | nondep フラグだけ | 26 | 26 | 26 |
| changedLet | 名前と値 | 26 | 26 | 26 |
| implicitBinder | λ の引数を暗黙指定に変更 | 17 | 17 | 17 |

## 135. 二つの関数の引数型を簡約する

第134章では、変数名だけが違う式から同じ型を推論した。今度は
推論した型を使って、関数に引数を渡せるかどうかを調べる。
次の例で `combine` は自然数を二つ受け取る関数だ。

```lean
example (combine : Nat → Nat → Nat)
    (f : let T := Nat → Nat; T) (g : let U := Nat → Nat; U) : Nat :=
  combine (f 0) (g 0)
```

`f 0` を検査するには、まず `f` の型が関数型だと確認する。
型の先頭にある `let` を簡約すると `Nat → Nat` が見える。
同じ計算を `g 0` の検査でも行う必要があるだろうか。

```mermaid
flowchart TD
  F["f の型から T を取り除いたキー"] --> A["let の本体は #0、値は Nat → Nat"]
  G["g の型から U を取り除いたキー"] --> A
  A --> B{"簡約済みか"}
  B -->|初回| C["let の値を代入し、関数型を保存"]
  B -->|2回目| D["保存済みの関数型を取得"]
  C --> E["0 が Nat か検査"]
  D --> E
```

[ComparisonCache](../lib/comparison_cache.rb) には二つの式の索引がある。
`@index` は元の構文を区別し、`@alpha_index` は束縛名を変えても
同じ番号を返す。後者を簡約のキーにも使う。共有するのは型の簡約結果で、
`f` と `g` 自体を同一視するわけではない。外側の変数を参照する式では
文脈も照合する。[回帰テスト](../test/comparison_cache_test.rb) では、
別の文脈や異なる `nondep` 指定に同じキーを与えないことを確認する。

| [比較試験](../tools/Limits.lean) | 二つの関数型の違い | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | --- | ---: | ---: | ---: |
| sharedDomain | 同じ let 式 | 29 | 29 | 29 |
| letDomainName | let の束縛名 | 31 | 29 | 29 |
| letDomainFlag | let の nondep 指定 | 35 | 35 | 35 |
| betaDomainName | 型を返す λ 式の束縛名 | 34 | 31 | 31 |

## 136. 関数を内側から呼ぶときも型の簡約を共有する

次の式では、外側と内側で同じ関数 `f` を呼び出す。
二つの呼び出しは引数が違うので、計算結果を使い回すことはできない。
共有できるのは、`f` の型を `Nat → Nat` に簡約する作業だ。

```lean
example (combine : Nat → Nat → Nat) (i : Nat)
    (f : let _a := i; Nat → Nat) : Nat :=
  combine (f 0) ((fun _y : Nat => f 1) 0)
```

外側で `f` の型を見ると、`i` は `#1` だ。内側のラムダ式を開くと、
同じ `i` が `#2` に移る。[term_key](../lib/comparison_cache.rb) は
式が使っていない束縛を飛ばし、共通の保存先と飛ばした段数を返す。

```mermaid
flowchart TD
  A["外側 f, i では let _a := #1"] -->|1段戻る| K["i の文脈で let _a := #0"]
  B["内側 y, f, i では let _a := #2"] -->|2段戻る| K
  K --> C["簡約結果 Nat → Nat を保存"]
  C --> D["外側で f 0 を検査"]
  C --> E["内側で f 1 を検査"]
```

簡約結果にも外側の変数が残る場合は、保存時と取得時に逆向きの変換が要る。
たとえば `fun z => Nat.add i z` の本体が `Nat.add #1 #0` なら、
二つ内側の文脈で取り出した本体は `Nat.add #3 #0` になる。
`z` は式自身の λ に束縛されているので `#0` のままだ。
[回帰テスト](../test/comparison_cache_test.rb) は通常の簡約と定義展開前の
簡約でそれぞれ逆向きの読み書きを試す。

| [比較試験](../tools/Limits.lean) | 先に検査する呼び出し | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | --- | ---: | ---: | ---: |
| openLetOuter | 外側 | 40 | 38 | 38 |
| openLetInner | 内側 | 40 | 38 | 38 |
| openBetaOuter | 外側 | 42 | 39 | 39 |
| openBetaInner | 内側 | 42 | 39 | 39 |

後半の二例では、関数型を `(fun _a : Nat => Nat → Nat) i` と書き、
引数の代入が必要な場合も同じ仕組みで共有できることを確かめている。

## 137. 二つの式の比較を内側の関数で再利用する

次の例では、関数 `use` の第2引数の型が `ProbeFn i` と書かれている。
渡す二つの関数は、片方が恒等関数で、もう片方が常に 0 を返す関数だ。
計算内容は異なるが、どちらの型も `Nat → Nat` になる。

```lean
def ProbeFn (_ : Nat) : Type := Nat → Nat

example (combine : Nat → Nat → Nat) (use : (i : Nat) → ProbeFn i → Nat)
    (i : Nat) : Nat :=
  combine (use i (fun x => x)) ((fun _y => use i (fun _ => 0)) 0)
```

型検査器はどちらの呼び出しでも `Nat → Nat` と `ProbeFn i` の
等価性を調べる。内側で `_y` を導入すると、`i` の番号が変わる。

```mermaid
flowchart TD
  A["外側の比較"] --> C["左辺 Nat → Nat"]
  A --> D["右辺 ProbeFn #0"]
  B["内側の比較"] --> C
  B --> E["右辺 ProbeFn #1"]
  E -->|未使用の束縛を一つ戻る| D
  C --> F["閉じた式の番号"]
  D --> G["式の番号と i を導入した文脈"]
  F --> H["二つのキーを並べて成功記録を検索"]
  G --> H
```

[ComparisonCache#pair](../lib/comparison_cache.rb) は左右の式ごとに
第136章の `term_key` を呼ぶ。片側は閉じていて、もう片側だけが局所変数を
使うこともある。型や簡約結果を返す場合と違い、保存するのは判定結果なので、
読み出すときに変数番号をずらす必要はない。

同じ `ProbeFn #1` が何度も現れたら、最も近い外側の変数番号が 1 だと
一度だけ調べ、式の番号をキーにして `@nearest` に記録する。これは
「最大で一段戻れる」という意味だ。Ruby の呼び出し側が直接渡した配列には
親の記録がないので、その場合は一段も戻らない。式の走査結果を共有しても、
変数の参照先は文脈ごとに確かめる。

内側の呼び出しを `use _y` に変えると、参照先も変わる。
`ProbeFn` は引数を使わないので最終的な型は同じになるが、型検査器は
その事実を再確認する必要がある。[比較試験](../tools/Limits.lean) では
引数を変えた場合にだけ、検査の手間が残ることを確かめる。

| 試験 | 先に検査する式 | 内側の引数 | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | --- | --- | ---: | ---: | ---: |
| sameOuter | 外側 | i | 49 | 41 | 41 |
| sameInner | 内側 | i | 49 | 41 | 41 |
| differentLocal | 外側 | _y | 52 | 52 | 52 |

[回帰テスト](../test/comparison_cache_test.rb) は、左右で別の変数を使う場合と
左右を入れ替える場合も扱う。関数の引数比較に失敗した記録は、式全体の
等価性に成功した記録と別に保つ。引数が異なっていても、関数の定義を
開けば同じ値が得られることがあるからだ。

## 138. Std.HashMap を入口に、依存する宣言を検査する

Ruby の `Hash` でキーから値を引くとき、値の型を意識することは少ない。
Lean の `HashMap α β` はキーの型を α、値の型を β と決めておく。
内部には、キーごとに値の型を選べる `DHashMap` が入っている。
ここでは選び方が `fun _ => β` なので、どのキーでも値の型は β になる。

次の矢印は宣言の型や本体に現れる名前を示す。読みやすいように一部を抜き出した。

```mermaid
flowchart TD
  I["HashMap.insert"] --> P["HashMap.inner<br/>内部の表を取り出す"]
  G["HashMap.get?"] --> P
  I --> D["DHashMap.insert"]
  I --> M["HashMap.mk<br/>更新後の表を包む"]
  G --> C["DHashMap.Const.get?"]
  G --> O["Option β<br/>値が見つからない場合も表せる"]
```

リポジトリのルートで次のコマンドを実行する。

```sh
ruby tools/module_replay.rb Std.Data.HashMap.Basic --only=Std.HashMap.insert --only=Std.HashMap.get? --steps=2000000
```

1. [Lean 側](../tools/Module.lean) がモジュールと依存先の宣言を
   `tmp/Std.Data.HashMap.Basic/modules.jsonl` に書く。各行の `deps` が図の矢印に当たる。
2. [Ruby 側](../tools/module_replay.rb) の `visit` が、二つの名前から依存先へ進む。
   先に検査した `HashMap.inner` は、もう一方から到達したときに結果を再利用する。
3. `tmp/Std.Data.HashMap.Basic/selected.json` で、両方の名前の結果が
   `checked` であることを確かめる。`generated` は帰納型の登録から生成した宣言、
   `assumed` は公理、`primitive` は商型の組み込み宣言を表す。

Lean 4.37.1 では 2,430 件の結果を得た。内訳は検査済み 2,239 件、
生成物 185 件、公理 3 件（`Classical.choice`、`Quot.sound`、`propext`）、
組み込み 3 件（`Quot`、`Quot.mk`、`Quot.lift`）だった。商型の登録は
4 宣言をまとめて行うが、今回の依存先として訪れた名前に `Quot.ind` はない。

この試験は挿入と検索の定義が型に合うかを検査する。挿入した値が検索で
返るという性質の証明や、指定した宣言から到達しない定理は対象に含めていない。

## 139. 射影の検査でコンストラクタの型を読む理由

フィールドが一つの型 `TreeProbe` を考える。コンストラクタの型は
`TreeProbe.mk : Nat → TreeProbe` だ。フィールド番号は 0 から始まるので、
0 番の型は矢印の左側にある `Nat` と分かる。

この型を `unsafe` として登録した場合、次の二つの式は違う経路を通る。
ここでの `x` は、呼び出し側がすでに局所文脈に入れた変数だ。

```mermaid
flowchart TD
  A["x の 0 番を読む"] --> B["局所文脈で x の型を引く"]
  B --> C["TreeProbe の登録情報を読む"]
  C --> D["TreeProbe.mk の型から Nat を返す"]
  E["TreeProbe.mk 1 の 0 番を読む"] --> F["対象の式に現れる TreeProbe.mk を検査"]
  F --> G["安全な検査で unsafe 定数を直接参照したので拒否"]
```

[infer_chain](../lib/checker.rb) は最初に射影の対象を検査する。
次に `projected_field_type` が型名と番号を確認し、`lookup` に
`infer_only: true` を渡してコンストラクタの型を読む。ここでもう一度
定数の使用許可を調べると、入力にコンストラクタが現れない左の経路まで
拒否してしまう。局所文脈そのものの正しさは呼び出し側が保証する。

| Kernel.check に渡す対象 | safe の型 | unsafe の型 |
| --- | --- | --- |
| x の 0 番 | Nat | Nat |
| TreeProbe.mk 1 の 0 番 | Nat | 拒否 |
| x の 1 番 | 拒否 | 拒否 |

[比較用の Lean コード](../tools/Safety.lean) の `familyProbe` と
[Ruby コード](../tools/safety_probe.rb) の `family_cases` でこの表を再現できる。

## 140. 射影の型が一致しないと、いつ検査が終わるか

レコード `ProbeTypes` のフィールド `first` と `second` には型が入る。
ここでは `p` と `q` を別々の公理として宣言し、中身を伏せておく。
`x : p.first` が与えられても、`x` を `q.first` の値として使える根拠はない。
両方のフィールド名が同じでも、型が等しいと確認できないからだ。

```mermaid
flowchart TD
  A["p.first と q.first を比較"] --> B["同じ型名とフィールド番号か"]
  B -->|はい| C["対象 p と q を比較"]
  C -->|等しい| D["成功"]
  C -->|確認できない| E["射影の対象を展開してみる"]
  B -->|いいえ| E
  E -->|式が変わった| F["変化後の式で比較を再開"]
  E -->|変化なし| G["残りの等価性規則を試す"]
  G --> H["この例では型不一致"]
```

[定義の展開](../lib/delta.rb) が止まると、[比較器](../lib/reduction.rb) に
両辺が戻る。`matching_projections?` は対象の比較を担当し、`core_child` は
射影の計算を試す。計算しても式が変化しなければ、対象の比較を繰り返さない。

次の値は、型不一致を報告できる最小のハートビート予算。予算を一つ減らすと
エラーの種類が時間切れに変わる。実行にかかった秒数とは別の指標だ。

| 試験 | 与えた値 | 要求した型 | 修正前の Ruby | 修正後の Ruby | Lean 4.37.1 |
| --- | --- | --- | ---: | ---: | ---: |
| otherPair | x | q.first | 39 | 33 | 33 |
| otherField | x | p.second | 26 | 24 | 24 |
| unknownFieldType | 0 | p.first | 17 | 15 | 15 |

[Lean の試験](../tools/Limits.lean) では `p` を `probePair`、`q` を
`otherPair`、`x` を `firstWitness` と呼ぶ。[Ruby の試験](../tools/limit_probe.rb)
では各予算を別スレッドで試し、直前の試行の消費量が混ざるのを防いでいる。

## 141. 同じ名前の定数に違う宇宙引数を渡す

Ruby で `[:max, :u, :v] == [:max, :v, :u]` は `false` になる。
配列の要素が並ぶ順番が違うからだ。一方、宇宙レベルとしては、どんな
`u` と `v` を選んでも両者の最大値は同じになる。

例として、宇宙引数を一つ取る型 `ProbeLevel` と、その型の値を用意する。

```lean
axiom ProbeLevel.{u} : Type u
axiom levelWitness.{u} : ProbeLevel.{u}
universe u v
noncomputable example : ProbeLevel.{max v u} := levelWitness.{max u v}
```

```mermaid
flowchart TD
  A["二つの型を比較"] --> B{"構文が同じか"}
  B -->|はい| C["等しい"]
  B -->|いいえ| D["証明の比較や定義の展開を試す"]
  D --> E{"同名の定数で宇宙引数も等しいか"}
  E -->|"max u v と max v u"| C
  E -->|"max u v と u"| F["残りの規則を調べる"]
  F --> G["この例では型不一致"]
```

[compare_once](../lib/reduction.rb) は定義の展開が止まったところで
[same_head?](../lib/delta.rb) を呼ぶ。名前と引数の個数が一致したら、
宇宙引数を一組ずつ [Levels.equal?](../lib/levels.rb) で調べる。
ここで成功すれば、もう一度簡約したり単元型か調べたりする手間を省ける。
最後の行で型が一致しない理由は、例えば `u = 0`、`v = 1` なら
`max u v` は 1 になるのに対し、`u` は 0 のままだからだ。

| 値の型にある max u v の比較相手 | 定数だけ | 両側に Nat.zero を適用 | 片側だけ生の数値リテラル 0 | 結果 |
| --- | ---: | ---: | ---: | --- |
| max u v | 3 | 6 | 23 | 受理 |
| max v u | 7 | 25 | 29 | 受理 |
| u | 10 | 28 | 28 | 型不一致 |

表の数値は宣言全体を検査する最小のハートビート予算。後ろの二列には
`ProbeAt.{u} : Nat → Type u` を使った。関数部分の比較に失敗すると
引数の比較まで進まないので、最後の行では 28 が二つ並ぶ。
試験は [Lean](../tools/Limits.lean) の `levelCases` と
[Ruby](../tools/limit_probe.rb) の `level_costs` で対にしている。

なお、Lean のソースに `ProbeAt.{u} 0` と書くと、引数は
`OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))` に展開される。
実験で生のリテラルを渡すには `mkRawNatLit 0` を使う。この区別をしないと、
数値を変換する処理まで測ることになる。

## 142. 数字から値を選ぶ辞書と、演算を選ぶ辞書

Ruby の `3 + 4` では、左辺のオブジェクトが持つ `+` メソッドを呼ぶ。
Lean は式をカーネルに渡す前に、どの演算を使うかを辞書として引数に加える。
ここでいう辞書は、値や関数をフィールドに持つレコードだ。

たとえば `OfNat Nat 7` は「自然数の 7 という記法をどんな Nat の値として
読むか」を決める辞書の型だ。`instOfNatNat 7` は値 7 を格納する。
`OfNat Nat 8` の辞書を渡すと、数値部分が型に含まれるため検査に失敗する。

```mermaid
flowchart TD
  A["ソースの 7 を Nat として読む"] --> B["Lean が instOfNatNat 7 を選ぶ"]
  B --> C["Ruby が OfNat Nat 7 という型を確認"]
  C --> D["OfNat.ofNat を展開"]
  D --> E["OfNat.mk Nat 7 7 のフィールド 0 を射影"]
  E --> F["格納された Nat の値 7"]
```

Ruby 版で辞書を明示的に渡してみよう。リポジトリのルートから実行できる。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

kernel = MiniLean::Prelude.new
n = const("Nat")
read = app(const("OfNat.ofNat", 0), n, nat(7))
term = app(read, app(const("instOfNatNat"), nat(7)))
p kernel.kernel_check(term) # ["const", "Nat", []]
p kernel.kernel_whnf(term)  # ["nat", 7]
```

足し算では関数を取り出す。`HAdd α β γ` の三つの型は左辺、右辺、結果に
対応する。三つとも Nat のとき、次の経路で通常の加算が選ばれる。

```mermaid
flowchart LR
  A["HAdd.hAdd"] --> B["instHAdd で作った辞書"]
  B --> C["Add.add"]
  C --> D["instAddNat のフィールド"]
  D --> E["Nat.add 3 4"]
  E --> F["7"]
```

[テスト](../test/numeric_classes_test.rb) では `instAddNat` の代わりに
`Nat.mul` を格納した辞書も渡す。すると同じ引数から 12 が返る。
この例は、カーネルが受け取った辞書を実際に使うことを示す。
べき乗では `NatPow` から `Pow`、さらに `HPow` の辞書を作る。

[NumericClasses](../lib/numeric_classes.rb) の `dictionary` は帰納型と
射影を登録し、`lift_operation` は既存の辞書から別の辞書を組み立てる。
すべて通常の宣言検査を通る。型クラスの候補を探索する処理は Lean が担う。

第141章と同じ比較で、今度は値の型にソースの `0` を使い、要求する型に
生のリテラルを使う。Lean 4.37.1 と Ruby の最小予算は、同じ宇宙引数で
40、順序を交換した場合に 46、不一致の場合に 28 だった。

## 143. なぜ n × 0 は計算できて 0 × n は止まるのか

Ruby で `n` が整数なら、どちらの積も 0 になる。証明の検査中には
`n : Nat` という型だけが分かり、値はまだ分からない場面がある。
このとき計算を進められるかは、再帰の定義がどちらの引数を見るかで決まる。

```mermaid
flowchart TD
  A["Nat.mul a b"] --> B{"右引数 b の形"}
  B -->|"0"| C["0 を返す"]
  B -->|"succ k"| D["Nat.add (Nat.mul a k) a"]
  B -->|"変数のまま"| E["分岐を選べない"]
  F["n × 0"] --> C
  G["0 × n"] --> E
```

次の二つの証明を Lean で比べよう。最初は両辺を計算するだけで済む。
二つ目は `n` が 0 の場合と後続数の場合を分け、帰納法の仮定を使う。

```lean
example (n : Nat) : Nat.mul n 0 = 0 := rfl

example (n : Nat) : Nat.mul 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih
```

[教材用の定義](../lib/primitives.rb) では `iterate_nat` が再帰子
`Nat.rec` の適用を組み立てる。Ruby の `count.times.reduce(initial)`
と同様に初期値と更新処理を渡す。ここで組み立てるのは式なので、
回数が未確定でもその式を型検査できる。

| 式 | 回数 | 初期値 | 直前の結果 acc から次の結果を作る式 |
| --- | --- | --- | --- |
| Nat.mul a b | b | 0 | Nat.add acc a |
| Nat.pow a b | b | 1 | Nat.mul acc a |
| Nat.sub a b | b | a | Nat.pred acc |

比較では左引数で再帰し、各段で右引数を待つ関数を作る。
`Nat.ble 0 b` はどんな `b` でも真なので、初期値は常に真を返す関数だ。
`Nat.beq 0 b` の初期値は `b` が 0 かを調べる関数になる。
両方が後続数なら、それぞれから一つずつ取り除いて比較する。

```mermaid
flowchart LR
  A["ble (succ i) (succ j)"] --> B["i の段で作った関数に j を渡す"]
  B --> C["ble i j"]
  C -->|"i が 0"| D["true"]
  C -->|"i が変数"| E["停止"]
```

[回帰試験](../test/nat_recursion_test.rb) は左右を別の変数にして、
引数の順序も確認する。公式モジュールの再検査では、公式の
`Nat.brecOn` を使った定義を読み込む。教材用の `Nat.rec` 版とは
途中の式や定義の展開回数が異なるため、[公式比較](../tools/CompareNat.lean)
で照合するのは各例の定義的等価性の判定結果だ。

## 144. 公式の定義で計算が止まった位置を調べる

前章と同じ二つの積を、公式の `Init.Prelude` にある定義で計算する。
次の例はリポジトリのルートから実行する。Lean は宣言の出力までを担当し、
Ruby が空の環境から依存先を検査して `Nat.mul` を登録する。

```ruby
require_relative "tools/module_replay"
include MiniLean::Terms

rows, = ModuleReplay.export("Init.Prelude")
kernel = ModuleReplay.checked_environment(rows, roots: ["Nat.mul"])
kernel.assuming(const("Nat")) do |n|
  mul = const("Nat.mul")
  p kernel.kernel_whnf(app(mul, n, nat(0)))
  term = kernel.kernel_whnf(app(mul, nat(0), n))
  head, = spine(term)
  p head.take(3)
end
```

出力は順に `["nat", 0]` と `["proj", "PProd", 0]` になる。
後者の 0 はフィールド番号だ。長い式のうち、`spine` で適用の引数を外し、
`take(3)` で射影のタグ、型名、番号だけを表示した。

```mermaid
flowchart TD
  A["Nat.mul a b"] --> B["Nat.brecOn が b に沿って再帰"]
  B --> C["PProd の先頭から計算結果を取り出す"]
  C --> D{"b の形が分かるか"}
  D -->|"b = 0"| E["初期値の 0 が得られる"]
  D -->|"b = n で値が未知"| F["組を作る再帰が進まず、射影が残る"]
```

`Nat.brecOn` は、それまでの計算結果を参照できる再帰の仕組みだ。
公式の実装は現在の結果と過去の情報を組にして運ぶ。型名 `PProd` は
その組を表す。途中の式まで観察すると、前章の短い定義と公式の定義が
どんな経路で同じ判定に到達するかを区別できる。

### 環境を返す条件

[checked_environment](../tools/module_replay.rb) の `roots` には調べたい
宣言名を渡す。依存先の検査に失敗したり、宣言が欠けていたりすれば例外になる。
公理は既定で一つも許可しない。必要なら `allowed_axioms` に名前を列挙する。
この指定は公理の内容を証明するものではない。入力には対象の公式版から
出力した宣言を使い、宣言名や依存情報が正しいことを前提とする。

### 式全体を照合する

[NatHeadProbe](../tools/nat_head_probe.rb) は 14 操作に対して
`n`、`Nat.succ n`、0、2 を組み合わせた 9 通りの入力を試す。
公式の `Kernel.check` と `Kernel.whnf` が返した型と弱頭正規形を
Ruby の結果と比較する。上の表示例のように先頭だけに切り詰めず、
束縛名や注釈まで含む木全体が一致することを要求する。

## 145. 定数を定義したモジュールを調べる

`Nat` を登録すると、`Nat.zero` と `Nat.succ`、再帰子 `Nat.rec` も
使えるようになる。どれも出所は `Init.Prelude` だ。一方、同じファイルに
ある掛け算の定義は、`Nat` だけを検査した段階ではまだ使えない。

```ruby
require_relative "tools/module_replay"

rows, = ModuleReplay.export("Init.Prelude")
kernel = ModuleReplay.checked_environment(rows, roots: ["Nat"])
%w[Nat Nat.zero Nat.succ Nat.rec Nat.mul].each do |name|
  p [name, kernel.contains_constant?(name), kernel.module_name_for(name)]
end
```

先頭の4行では `true` と `"Init.Prelude"` が返る。最後の行では
`false` と `nil` が返る。型検査器が定数を使えるかどうかと、
その名前の出所を知っているかどうかは別々に調べる。

```mermaid
flowchart TD
  A["公式のモジュール一覧"] --> B["読み込み順に番号を振る"]
  B --> C["宣言名から番号を引く表"]
  B --> D["コード生成用の補助名から番号を引く表"]
  C --> E["環境に登録された宣言だけに出所を付ける"]
  E --> F["module_index_for で番号を選ぶ"]
  D --> F
  F --> G["module_name_for でモジュール名に戻す"]
```

たとえばコード生成で追加された補助名には、出所だけがあり、型を持つ
定数がないことがある。Ruby 版はその名前を勝手に公理として登録しない。
両方の表に同じ名前がある場合の優先順位は
[Environment#module_index_for](../lib/environment.rb) で確認できる。

[ModuleExport](../tools/module_export.rb) は宣言の列と、元のモジュール一覧を
一緒に保持する。選択した宣言だけに番号を振り直すと、公式の番号とずれる。
同じ宣言が複数のモジュールに現れるときも、元の読み込み順で最初の番号を使う。

一度出力した後は、上の `rows, = ...` の行を
`rows = ModuleExport.read("tmp/Init.Prelude/modules.jsonl")` に替えて試せる。
`modules.jsonl.header` に記録した SHA-256 と宣言ファイルの照合は、
別の実行結果との取り違えを検出するためのものだ。ファイルの提供元は保証しない。

## 146. 同じ環境から掛け算と商型を別々に検査する

`Eq` と `Nat` が使える環境を作り、そこから二つの実験を始めよう。
第145章の例を実行した後なら、保存した宣言をそのまま使える。

```ruby
require_relative "tools/module_replay"
rows = ModuleExport.read("tmp/Init.Prelude/modules.jsonl")
source = ModuleReplay.from_export(rows)
base = source.checked_branch(roots: ["Eq", "Nat"])
math = base.checked_branch(roots: ["Nat.mul"])
quot = base.checked_branch(roots: ["Quot"])
[base, math, quot].each do |branch|
  k = branch.checker
  p [k.constant_names.size, k.contains_constant?("Nat.mul"), k.quotient_initialized?]
end
p (quot.checker.constant_names - base.checker.constant_names).sort
```

```mermaid
flowchart TD
  A["source　宣言の読み込み元"] --> B["base　Eq と Nat から7定数"]
  B --> C["math　Nat.mul と依存先を加え28定数"]
  B --> D["quot　商型の4定数を加え11定数"]
  B --> E["追加検査が失敗"]
  E --> F["例外を返す。base は7定数のまま"]
```

| 環境 | 定数の数 | Nat.mul があるか | 商型が初期化済みか |
| --- | ---: | --- | --- |
| base | 7 | false | false |
| math | 28 | true | false |
| quot | 11 | false | true |

`quot` で増えるのは `Quot`、`Quot.mk`、`Quot.lift`、`Quot.ind`。
`Quot.sound` は別の公理なので、ここには含まれない。単に同名の定数を
登録しても `quotient_initialized?` は真にならない。

[checked_branch](../tools/module_replay.rb) は読み込んだ宣言の表を共有し、
検査結果の表と[環境](../lib/environment.rb)を枝ごとに複製する。
すでに検査した依存先の本体は再検査しない。新しい枝でも、親が使った
公理を含めて `allowed_axioms` の許可を確認する。検査中に例外が出たら
子を返さないので、親から別の実験を始められる。

名前だけを知るには `constant_names` を使う。型や本体も読む場合は
`each_constant` が名前と定数情報のコピーを順に返す。たとえば
`math.checker.each_constant.to_h.fetch("Nat.mul").type` で掛け算の型を取得できる。
順序には依存せず、二つの環境を比べるときは名前をキーにする。

## 147. 商型を登録した直後に、もう一つ公理を追加できるか

ハートビートは、カーネルが計算量を制限するための単位です。
予算を 1 に絞ると、同じ型を登録できる実装同士でも、どこで検査を行うかの違いが見えてきます。

```mermaid
flowchart TD
  A["親環境に Eq がある"] --> B{"商型は初期化済み？"}
  B -->|はい| C["そのまま返す"]
  B -->|いいえ| D{"Eq とその構成子の形が正しく、4つの名前が空いている？"}
  D -->|いいえ| E["エラー。親環境は変わらない"]
  D -->|はい| F["固定の型を組み立てて子環境に登録"]
  F --> G["初期化済みと記録"]
  G --> H["通常の公理 AfterQuot を追加"]
  H --> I["型検査に予算を使える"]
```

[`declare_quotient`](../lib/quotient.rb) を読むと、`@schemes` の値は
`[宇宙変数の配列, 型, nil]` です。末尾の `nil` は展開する定義本体がないことを示します。
型は Ruby のコードが組み立てます。例えば `Quot.mk` は、型 α、関係 r、代表元 a を受け取り、
`Quot r` を返します。ここで外部から自由な型を渡せると、検査を経ずに任意の宣言を登録できてしまいます。
この経路は `Quot`、`Quot.mk`、`Quot.lift`、`Quot.ind` に限ります。
教材が追加する公理 `Quot.sound` は通常の型検査を通ります。

### 実験

`ruby tools/quotient_probe.rb` は、新しいスレッドで商型を登録し、
同じスレッドで続けて `AfterQuot : Prop` を登録します。中断要求を渡すのは商型の登録時だけです。

| 商型登録時の条件 | Lean 4.37.1 と Ruby の結果 | 次の公理 |
|---|---|---|
| 予算 1、深さ 1 | 成功 | 成功 |
| 同じ制限で中断要求あり | 成功 | 成功 |

以前の Ruby 版は最初の行で時間切れ、次の行で中断になりました。
通常の宣言と同じ手順で四つの型を再検査していたためです。
今は [登録テスト](../test/registration_test.rb) が、登録後に四つの型を一つずつ取り出し、
各宇宙変数を有効にした上で、その型がどの宇宙に属するかを別途検査します。

## 148. 2 の 2 乗が 8 バイトの制限に触れる理由

結果の 4 は 8 バイトに収まります。それでも Lean 4.37.1 は、上限が 8 バイトのときに
`Nat.pow 2 2` の計算を拒否します。巨大な整数を作ってから大きさを測ると、
検査する前にメモリを使い切るおそれがあります。そこで、計算前に結果のサイズの上界を求めます。

```mermaid
flowchart TD
  A["Nat.pow base count"] --> B{"指数は UInt32 に収まる？"}
  B -->|いいえ| C["指数の範囲エラー"]
  B -->|はい| D{"底は 0 または 1？"}
  D -->|はい| E["計算する"]
  D -->|いいえ| F["底のバイト数 × 指数"]
  F --> G{"上限を超える？"}
  G -->|はい| H["累乗の見積もりで拒否"]
  G -->|いいえ| E
```

64 ビット版では、小さな自然数も 1 ワード、つまり 8 バイトとして数えます。
底が 2、指数が 2 なら見積もりは 8 × 2 = 16 バイトです。上限を 16 にすると計算できます。
同じ答えになる `Nat.mul 2 2` は積のサイズを検査するため、上限 8 でも通ります。
この違いは [primitive](../lib/primitives.rb) の中で、
`check_growth` と `checked_nat` が演算の前後どちらにあるかを追うと分かります。

### 実験

次のコードはプロセスの環境変数を変更せず、検査器ごとに上限を指定します。
指定を省略すると、[NatSize](../lib/nat_size.rb) の読み込み時に取得した
`LEAN_NAT_MAX_SIZE` が使われます。未指定時の既定値は 128 MiB です。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

[8, 16].each do |bytes|
  kernel = MiniLean::Prelude.new(nat_max_bytes: bytes)
  %w[Nat.pow Nat.mul].each do |name|
    result = kernel.whnf(app(const(name), nat(2), nat(2)))
    p [bytes, name, result]
  rescue MiniLean::Error => error
    p [bytes, name, error.kind, error.message]
  end
end
```

## 149. 定義がないのに 6 + 2 を計算できるのはなぜか

空の環境で `Nat.add 6 2` を型検査すると、定数 `Nat.add` が見つかりません。
ところが同じ式を公式カーネルの `whnf` に直接渡すと 8 が返ります。
この関数は、呼び出し側が用意した式の外側を計算します。計算できたことだけでは、
その環境で式に正しい型が付くとは分かりません。

```mermaid
flowchart TD
  A["Nat.add 6 2"] --> B{"何を問い合わせる？"}
  B -->|型検査| C{"環境に Nat.add がある？"}
  C -->|いいえ| D["unknownConstant"]
  C -->|はい| E["関数の型と各引数を検査"]
  B -->|弱頭簡約| F{"定数名・宇宙引数・引数の個数が一致？"}
  F -->|はい| G{"左右を数値として読める？"}
  G -->|はい| H["組み込みの加算で 8"]
  G -->|いいえ| I["通常の定義展開を試す"]
  F -->|いいえ| I
  I --> J["展開できる本体がなければ停止"]
```

### 公理と定義の違いを観察する

`Nat.add : Nat → Nat → Nat` と `x : Nat` を公理として登録します。
公理には型だけがあり、展開できる本体はありません。

| 問い合わせ | 結果 | 理由 |
|---|---|---|
| `whnf (Nat.add 6 2)` | 8 | 両引数が数値 |
| `whnf (Nat.add x 2)` | `Nat.add x 2` | x の値が分からず、加算の本体もない |
| `Nat.add x 2` と `Nat.succ (Nat.succ x)` は定義的に等しいか | false | 公理の型から再帰規則は導けない |

Ruby では `MiniLean::Checker.new` がこの挙動を再現します（既定値は `lean_nat: true`）。
公式の定義を読み込むと、[通常の定義展開](../lib/kernel_reduction.rb) が使えます。
教材用の `MiniLean::Prelude` は加算の定義を登録します。
[`reduce_add`](../lib/nat_reduction.rb) で途中の式を短く保つ仕組みは第187節で説明します。

### 実験

`ruby tools/bare_nat_probe.rb` を実行すると、[Lean 側](../tools/BareNat.lean) と
[Ruby 側](../tools/bare_nat_probe.rb) が同じ入力を組み立てます。
たとえば `const("Nat.mul")` と `const("Nat.mul", 0)` は、配列の末尾が
それぞれ `[]` と `[0]` になります。後者は宇宙引数が一つ余分です。
空の環境で 6 と 2 を与えると、前者だけが 12 になります。

## 150. 等価性の判定で、どちらの式を先に計算するか

### 真偽値の計算を証明に使う

`Nat.beq 0 0` が `Bool.true` と等しいことを確かめるには、左辺を計算すれば十分です。
Lean はこのように計算を使って命題を証明する方法を支援しています。
右辺が定数 `Bool.true` なら、左辺の型を調べる前に次の近道を試します。

```mermaid
flowchart TD
  A["構文比較では未決定"] --> B{"右辺は定数 Bool.true？"}
  B -->|はい| C{"左辺に自由変数がない、または eagerReduce が有効？"}
  C -->|はい| D["左辺を弱頭正規形にする"]
  D --> E{"結果は定数 Bool.true？"}
  E -->|はい| F["等しい"]
  B -->|いいえ| G["型を推論して証明無関係性を調べる"]
  C -->|いいえ| G
  E -->|いいえ| G
```

この近道の二つの判定では定数名を見ます。
違いを観察するため、わざと宇宙引数を一つ余分に付けた式を作ります。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

k = MiniLean::Prelude.new
same = app(const("Nat.beq"), nat(0), nat(0))
extra = const("Bool.true", 0)
p k.kernel_is_def_eq?(same, extra)         # true
p k.kernel_is_def_eq_guarded?(extra, same) # false
```

逆向きでは右辺が関数適用なので近道に入りません。
左辺の型推論で余分な宇宙引数が見つかり、例外が発生します。
`guarded?` は例外を受け取ると false を返します。
これは不正な入力で比較の順序を観察する実験です。型検査には `kernel_check` を使います。

### 部分適用の引数は末尾から比較する

`def ignoreBoth (_ _ : Nat) : Nat := 0` という定義を考えます。
次の二つの式はそれぞれ関数と自然数で、結果の型が違います。
この組を直接比較器に渡すと、同じ定義の本体を開く前に何が起きるかを観察できます。

```mermaid
flowchart TB
  A["ignoreBoth (2 ^ 3)"] --> C["末尾の引数を比較"]
  B["ignoreBoth 0 0"] --> C
  C --> D["2 ^ 3 と 0"]
  D --> E{"累乗の見積もり 24 バイトが上限を超える？"}
  E -->|はい| F["例外を返す"]
  E -->|いいえ| G["8 と 0 が異なるので定義を展開して比較を続ける"]
```

[Ruby の比較処理](../lib/delta.rb) では `xs[-1]` と `ys[-1]` から始めます。
片方の配列が尽きるまでにすべて一致したとき、最後に長さも確認します。
最初に長さだけを調べてしまうと、上限が 16 バイトのときに出るはずの例外を見逃します。

## 151. 二つの引数が同じ let を使うとき

次の二つの型を持つ関数 f と g に、それぞれ 0 を渡す場面を考えます。

```lean
def exampleCalls
    (f : let F := Nat → Nat; let T := F; T)
    (g : let T := Nat → Nat; T) : Nat :=
  f 0 + g 0
```

`f 0` の型を調べるには、f の型が関数型になるまで計算します。
F の値を代入した時点で、残りの式は g の型と同じになります。

```mermaid
flowchart TD
  A["f の型"] -->|F を代入| B["let T := Nat → Nat; T"]
  B -->|T を代入| C["Nat → Nat"]
  C --> D["内側と外側の両方に結果を記録"]
  E["g の型"] --> F{"内側の式の記録がある？"}
  D --> F
  F -->|ある| G["Nat → Nat を再利用"]
  F -->|ない| H["T を代入して計算"]
```

[core_lets](../lib/kernel_reduction.rb) の `pending` は、結果を待っている式の配列です。
式を開く前にキャッシュを調べます。結果が見つかるか、先頭が let 以外になると、
`reverse_each` で内側から順に結果を保存します。
射影の対象を展開せずに止める簡易モードでは、新しい結果を保存しません。

### どこで一回分の差が出るか

[比較試験](../tools/Limits.lean) は足し算の定義に依存しないように、上の例の加算を
公理 `combine : Nat → Nat → Nat` に置き換え、宣言全体の検査に必要な予算を測ります。

| 試験 | 共通部分が現れる順番 | Lean 4.37.1 と Ruby の最小予算 |
|---|---|---:|
| letInnerFirst | 内側を計算してから外側で使う | 38 |
| letOuterFirst | 外側を計算してから内側を使う | 38 |
| innerSubst | F への代入で同じ式になる | 38 |
| projLet | 構造体から取り出した型の中に同じ式がある | 50 |

最初の三例で外側の結果だけを記録すると、もう一度 T を開くために予算が 39 必要でした。
`ruby test/resource_test.rb` では、各行の予算を 1 減らすと時間切れになることも確かめます。

長い let の列では、代入のたびに本体全体をたどると処理時間が膨らみます。
[ComparisonCache](../lib/comparison_cache.rb) は、式を識別するときに記録した
変数の参照範囲を使い、外側の変数を参照しない部分をそのまま返します。

## 152. 証明から構成子を復元したあと、どの処理に戻るか

第107節の K 規則を、関数型を返す再帰子で試します。
二つの型がそれぞれ `Nat → Nat` と定義的に等しいことを、`rfl` で確認できます。

```lean
inductive ProbeK : Nat → Prop where
  | intro : ProbeK Nat.zero

axiom probeKProof : ProbeK Nat.zero

example : ProbeK.rec (motive := fun _ _ => Type) (Nat → Nat) ProbeK.intro = (Nat → Nat) := rfl
example : ProbeK.rec (motive := fun _ _ => Type) (Nat → Nat) probeKProof = (Nat → Nat) := rfl
```

二つ目の証明には本体がありません。それでも `probeKProof` の型を読むと、
唯一の構成子 `ProbeK.intro` の型と添字まで一致します。
そこで [k_constructor](../lib/recursor.rb) は、主引数の代わりに使える構成子を返します。

```mermaid
flowchart TD
  A["主引数の型を推論"] --> B{"K 規則の候補と型が一致する？"}
  B -->|はい| C["候補の構成子を主引数にする"]
  B -->|いいえ| D["元の主引数を保つ"]
  C --> E["主引数が証明なら本体を展開しない"]
  D --> E
  E --> F{"構成子に対応する計算規則がある？"}
  F -->|はい| G["宇宙引数を確認し、計算規則の右辺に引数を渡す"]
  F -->|いいえ| H{"構造体の η 展開が使える？"}
  H -->|はい| I["フィールドを射影で補う"]
  I --> G
  H -->|いいえ| J["簡約を止める"]
  G --> K["通常の β 簡約へ"]
```

### Ruby の処理を計算予算で確かめる

[公式比較試験](../tools/Limits.lean) では、この型を引数 f の型として使い、
`fun f => f 0` を検査します。関数適用には f の型が必要なので、再帰子の計算が起こります。
対照例の `fun f => 0` は f を使いません。各数値は宣言全体に必要な最小ハートビートです。

| 試験 | 主引数と処理 | Lean 4.37.1 と Ruby |
|---|---|---:|
| kCtor | 構成子を直接渡す | 52 |
| kProof | 公理の型から同じ構成子を復元する | 52 |
| kUnused | 公理を渡すが f を使わない | 36 |
| boxEta | 構造体の値から射影でフィールドを補う | 47 |
| boxCtor | 構造体の構成子とフィールドを直接渡す | 50 |

最後の二例には `Nat` のフィールドを一つ持つ構造体を使っています。
構造体の値を先に簡約した場合、η 展開の可否は簡約後の値の型を調べて判断します。

K 規則で分岐を直接返していた旧実装でも、最初の二例の答えは同じでした。
しかし両方とも予算 48 で通り、公式版が拒否する予算でも宣言を受け入れていました。
通常の計算規則を通すことに加えて、束縛名だけが異なる入れ子の型を
第56節の索引で比較すると、予算 51 では時間切れ、52 では成功という境界まで一致します。

## 153. 注釈が 2,048 段あっても再帰を見落とさない

次の二つの構成子候補を見比べてください。どちらも二番目の引数に
宣言中の型 `FieldTree` が現れます。

| 構成子の型 | 通常の宣言での判定 |
|---|---|
| `Nat → FieldTree → FieldTree` | 受理。子の木について帰納法の仮定が一つ増える |
| `Nat → (FieldTree → Nat) → FieldTree` | 拒否。関数の入力側に宣言中の型がある |

Lean の式には、元のソースに関する情報などを付ける `mdata` があります。
二番目の引数に現れる `FieldTree` をこの注釈で 2,048 回包んでも、
正値性の判定は変わりません。Ruby のメソッドを注釈の数だけ再帰呼び出しすると、
判定に到達する前にスタックを使い切ることがあります。

```mermaid
flowchart TD
  A["構成子の型を配列に積む"] --> B{"調べる式が残っている？"}
  B -->|はい| C["末尾から一つ取り出す"]
  C --> D{"同じ配列を調べた？"}
  D -->|はい| B
  D -->|いいえ| E{"宣言中の型の名前がある？"}
  E -->|はい| F["出現あり。正値性の検査で位置を調べる"]
  E -->|いいえ| G["式の子だけを逆順に積む"]
  G --> B
  B -->|いいえ| H["出現なし"]
```

### 探索と置換で、共有できる結果が違う理由

[`each_subterm`](../lib/inductive.rb) が調べるのは定数の出現です。
同じ配列を二度調べる必要はないので、`Hash#compare_by_identity` で訪問済みの式を記録します。
注釈の中では本体だけを調べます。どの要素が子の式かは
[`VARIABLE_CHILDREN`](../lib/terms.rb) にまとまっています。

一方、[`abstract_local`](../lib/binders.rb) は局所変数を束縛変数の番号に変換します。
同じ x でも、直下なら 0、内側の λ を一つ越えれば 1 です。
そこで `rewrite_atoms` は深さごとに別の表を使います。

```ruby
require_relative "lib/checker"
include MiniLean::Terms

x = local
term = lam(x, x)
p abstract_local(term, x)
# ["lam", ["var", 0], ["var", 1]]
```

### 不正な宣言では、最初のエラーも比較する

共通パラメータが `Nat` の帰納型に、引数型が `Bool` で戻り値に未登録の定数を使う
構成子を渡すと、公式版は先に `unknownConstant` を返します。
入れ子の型を探す段階では先頭の Π を開くだけで、引数型の照合は構成子の型検査後に行うためです。

パラメータ数にも境界があります。64 ビット版で `2^63 - 1` は個数として表現できますが、
先頭に Π がない宣言では引数不足です。`2^63` は個数自体が上限を超えます。
Ruby 版では最初に個数の上限を検査し、次に実際の束縛数と比較してから
`Array#take` を呼びます。これで Windows でも Ruby の `RangeError` を避けられます。

## 154. 二つのリストが一つの補助再帰子を共有する条件

左右のフィールドに、自然数を受け取って木を返す関数のリストを持つ木を考えます。
次の例では左の関数の引数を i、右を j と書きました。

```lean
inductive BranchTree where
  | mk : List ((i : Nat) → BranchTree) → List ((j : Nat) → BranchTree) → BranchTree

#check @BranchTree.rec

noncomputable def rightResult (t : BranchTree) : Nat :=
  BranchTree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ _ _ right => right) 7 (fun _ _ _ tail => tail) t

example : rightResult (.mk [] []) = 7 := rfl
```

`#check` の出力には二つの motive があります。motive は各入力に対する結果の型を指定します。
`motive_1` は木に、`motive_2` は左右どちらのリストにも使います。
ここでは両方の結果を自然数にしています。

```mermaid
flowchart TD
  A["BranchTree.mk 左 右"] --> B["木の分岐"]
  L["左のリスト"] --> R["BranchTree.rec_1"]
  S["右のリスト"] --> R
  R --> N["空なら 7"]
  R --> C["要素があれば残りの結果を返す"]
  R -->|左の結果| B
  R -->|右の結果| B
  B --> D["右の結果を選ぶ"]
```

共有するのは計算規則です。木の分岐には、左と右それぞれの帰納法の仮定が渡ります。
空のリストを二つ渡すと、右の結果は 7 です。Lean 4.37.1 のコード生成器は
この再帰子の直接呼び出しに対応していないので、`noncomputable` を付けました。
最後の行ではカーネルが定義を展開して等しさを確認します。

### Ruby でどのように同じ型を見つけるか

[`container_id`](../lib/nested.rb) は一つの帰納型宣言の中で、束縛名と暗黙指定を
無視した式に番号を付けます。最初のフィールドを `List ((i : Nat) → BranchTree)`
に固定して、二番目を変えた場合の結果は次のとおりです。

| 二番目の要素型 | 補助再帰子 | motive | 分岐 |
|---|---:|---:|---:|
| `(j : Nat) → BranchTree` | 1 | 2 | 3 |
| `{i : Nat} → BranchTree` | 1 | 2 | 3 |
| `Nat → (fun X : Type => X) BranchTree` | 2 | 3 | 5 |
| `Bool → BranchTree` | 2 | 3 | 5 |

三行目の結果型は β 簡約すれば `BranchTree` になります。補助型を選ぶ時点では
まだ関数適用が残っているので、別の番号が付きます。リストの種類が一つ増えると、
空リストと先頭要素を持つリストの二つの分岐が増えます。

同じ番号を使う場合、構成子と再帰子の型には最初に見つけた名前 i が残ります。
`replace_containers` は、外側の型パラメータがある場合に、フィールドの位置に応じて
変数番号をずらしてから置き換えます。[Ruby テスト](../test/nested_test.rb) では
型パラメータが二つある例と、上の計算で 7 が得られる例を検査します。

## 155. カーネルが自分で作った計算規則を検査する

自然数の再帰子に `Nat.succ n` を渡すと、後者の分岐に n と再帰呼び出しの結果が渡ります。
次の例で `P` は任意の自然数に対して結果の型を指定します。

```lean
example (P : Nat → Type) (zero : P 0)
    (step : (i : Nat) → P i → P (Nat.succ i)) (n : Nat) :
    Nat.rec (motive := P) zero step (Nat.succ n) =
      step n (Nat.rec (motive := P) zero step n) := rfl
```

左辺の型は `P (Nat.succ n)` です。右辺でも、再帰呼び出しの型は `P n` なので、
step の結果の型は `P (Nat.succ n)` になります。計算しても型が変わらない性質を
**型保存**と呼びます。この例の `rfl` は型が揃うことに加えて、値も定義的に等しいことを確認します。

```mermaid
flowchart TD
  A["相互再帰する再帰子をすべて仮登録"] --> B["構成子ごとに再帰子の適用を組み立てる"]
  B --> C["簡約前の型を推論"]
  B --> D["通常の簡約器で弱頭正規形を求める"]
  D --> E["簡約後の型を推論"]
  C --> F{"二つの型は定義的に等しい？"}
  E --> F
  F -->|いいえ| R["宣言全体を取り消す"]
  F -->|はい| G{"全構成子を調べた？"}
  G -->|いいえ| B
  G -->|はい| H{"入れ子の補助型がある？"}
  H -->|はい| I["復元した構成子と再帰子の型、計算規則の右辺を型検査"]
  I -->|失敗| R
  I -->|成功| J["登録を確定"]
  H -->|いいえ| J
```

### Ruby のコードを追う

[`check_rule_type`](../lib/recursor.rb) は、パラメータ、motive、分岐、フィールドを
一度 λ で束縛し、外から順に引数型を `context` の先頭に追加します。
これで具体的な n や P を選ばずに、変数のまま検査できます。
簡約には、利用者の式を計算するときと同じ `whnf` を使います。

### なぜ簡約前の右辺も検査するのか

入れ子の補助型を元の型に戻すと、引数に使った型の誤りが表面化する場合があります。
たとえば `(fun _ : Nat => rhs) Prop` は Nat を期待する位置に Prop があり、型が合いません。
先に β 簡約すると引数が消えて rhs だけが残ります。
そこで [復元後の検査](../lib/nested.rb) は右辺全体を `infer` に渡し、引数も調べます。

[`registration_test.rb`](../test/registration_test.rb) では、一つの検査器だけで
規則を作るメソッドを上書きし、この誤りと、どんな分岐でも 0 を返す誤りを再現します。
検査に失敗した後、登録済みの名前の一覧が元と一致し、同じ型名を再び使えることも確かめます。

## 156. 再帰引数はどこで使うのか

型 `T : Type` にコンストラクタを一つだけ与えます。`mk : Nat → T` なら、
分岐には自然数が渡されます。`mk : T → T` なら、子に対する計算結果も必要です。
後者には有限の値を作る出発点がありません。それでも宣言自体は検査できます。

```mermaid
flowchart TD
  A["T の型を検査"] --> B["全員の検査後に名前を登録"]
  B --> C["mk の引数の宇宙と正値性を確認"]
  C --> D["分岐の型を作る"]
  C --> E["計算規則を作る"]
  D --> F["子 x : T から帰納法の仮定 h : P x を作る"]
  E --> G["子 x : T から h に渡す再帰呼び出し rec x を作る"]
  F --> H["計算の前後で型が一致するか確認"]
  G --> H
```

図では再帰子の共通引数を省略しました。`P` は値ごとに結果の型を決める関数です。
たとえば分岐が `step : (x : T) → P x → P (mk x)` なら、
`rec (mk x)` を `step x (rec x)` に簡約しても結果の型は `P (mk x)` です。
[recursor_branch](../lib/recursor.rb) は左右の経路でそれぞれ引数の型を弱頭簡約し、
再帰先を探します。関数型の引数では、Π の束縛を開いて戻り値まで進みます。

| 宣言の形 | Lean 4.37.1 と Ruby で受理に必要な最小 heartbeat |
| --- | ---: |
| 空の Type、空の Prop | 各 10 |
| 添字が Nat の空の型族 | 23 |
| 引数なしのコンストラクタが一つの Type、Prop | 順に 27、30 |
| 引数なしのコンストラクタが二つの Type | 44 |
| mk が Nat を受け取る Type | 42 |
| mk が T を受け取る Type | 50 |

[公式側](../tools/Limits.lean) は試行ごとに新しいタスクで予算を増やして境界を探します。
[Ruby 側](../tools/limit_probe.rb) は新しいスレッドで測り、境界とその一つ手前を再試行します。
この比較で、型の登録時に検査を繰り返すと空の型で 1、添字付きで 3 だけ余計に消費すると分かりました。
表の値はこの八つの宣言での実測値です。

## 157. 同じ型をいつ再検査するか

`T : Type → Type` のコンストラクタを `node : (α : Type) → T α → T α` とします。
最初の引数 α は型族とコンストラクタに共通です。
[common_parameters と open_params](../lib/inductive.rb) は最初の型族から
パラメータの型を読み取り、ほかの型族とコンストラクタではその型と定義的に等しいかを調べます。
Ruby の配列として同じ形でも、等価性判定に入る回数が計算予算に影響します。

```mermaid
flowchart TD
  A["T の型を検査し、α の型を Type と記録"] --> B["node 専用のキャッシュを開く"]
  B --> C["引数の T #0 を検査"]
  C --> D["子 x を文脈に追加"]
  D --> E["戻り値の T #1 を検査"]
  E --> F["同じ α を指すので T α の型を再利用"]
  F --> G["キャッシュを閉じる"]
  G --> H["node の α の型と記録済みの Type を比較"]
```

`#0` は直近の束縛を指します。子 x が加わると `#0` は x を、`#1` は α を指します。
このため [ComparisonCache](../lib/comparison_cache.rb) は式と文脈を一緒に扱います。
Ruby でメモ化する際、配列そのものをキーにすると、この例では同じ型の再利用を逃します。
逆に異なる文脈の `#0` を同じ変数として扱えば、別の型を誤って再利用する危険があります。

[比較試験](../tools/limit_probe.rb) では `node` の最小予算が修正前の 75 から公式と同じ 71 になりました。
共通パラメータ一つでコンストラクタがない場合は 16、引数なしの葉は 45、
α の値を一つ格納する場合は 54、空の型族二つの相互宣言は 45 です。

## 158. 未知の自然数にも型はある

次の例では、自然数 `i` に応じてフィールドの型を計算します。

```lean
def F (i : Nat) : Type :=
  Nat.rec (motive := fun _ => Type) Nat (fun _ acc => acc) i

inductive Packet (i : Nat) : Type where
  | mk : F i → Packet i

#check @Packet.mk 0 (7 : Nat)
```

最後の行では `@` で暗黙の引数 i を明示し、0 を指定します。
7 の型も `Nat` と明示すると、型検査の際に `F 0` が `Nat` に簡約され、7 を渡せます。
一方、宣言を検査する時点では `i` の値は分かりません。
再帰子は対象の型を調べた後、どの計算規則を使うか決められずに止まります。
このとき `i : Nat` という情報は必要です。

```mermaid
flowchart TD
  A["Π (i : Nat) を開く"] --> B["一意な札 x を作り、型 Nat を記録"]
  B --> C["F x を弱頭簡約"]
  C --> D["Nat.rec が対象 x の型を照会"]
  D --> E["型は Nat、値は未知なので式を保つ"]
  E --> F["束縛を閉じ、札を変数番号に戻す"]
  F --> G["宣言の検査を終え、元の型の表に戻す"]
```

[telescope](../lib/binders.rb) は Π を開くたびに札と型を対応付けます。
[infer_core](../lib/checker.rb) が参照できるのはその表に載った札だけです。
[inductive](../lib/inductive.rb) の `ensure` が例外時にも元の表を復元します。
同じ名前を持つ二つの束縛も、Ruby の `Object.new` で別々の札を発行すれば区別できます。

[回帰テスト](../test/registration_test.rb) では `F` を展開した式を直接渡します。
上流テストでは、この処理の不具合が `Decidable` の検査に現れ、依存する自然数演算の読み込みも止まりました。
そこで [数値境界の比較](../tools/nat_size_probe.rb) が途中で止まったときは、
読み込めなかった演算と最初に失敗した宣言を一緒に表示します。

## 159. 関数を格納する木と厳密正値性

`Tree.mk : (Nat → Tree) → Tree` のフィールドは、番号を受け取ると子を一つ返す関数です。
帰納法の分岐では、子を返す関数 `f` に対して、各番号の子についての仮定
`(i : Nat) → P (f i)` を使えます。一方、`Tree → Nat` は木を消費する関数です。
これを同じ要領で再帰先として扱うことはできません。

検査の出発点はコンストラクタの引数一つの型です。
たとえば `Tree.mk : (Nat → Tree) → Tree` なら、下図には括弧の中の `Nat → Tree` を渡します。

```mermaid
flowchart TD
  A["型の先頭を簡約"] --> B{"宣言中の型が現れるか"}
  B -->|いいえ| C["このフィールドの正値性検査を終了"]
  B -->|はい| D{"関数型か"}
  D -->|はい| E{"引数側に宣言中の型が現れるか"}
  E -->|はい| F["拒否"]
  E -->|いいえ| G["束縛を開き、戻り値へ進む"]
  G --> A
  D -->|いいえ| H["共通パラメータと添字を検査"]
```

| フィールドの型 | 判定 | 判定に届く最小 heartbeat |
| --- | --- | ---: |
| Nat → Nat | 受理 | 47 |
| Nat → Tree | 受理 | 61 |
| Nat → Nat → Tree | 受理 | 68 |
| Tree → Nat | 拒否 | 9 |
| (Tree → Nat) → Nat | 拒否 | 13 |

最後の行では外側の関数の引数が `Tree → Nat` です。この時点で引数側に木が現れます。
厳密正値性では、矢印の左側に二度入っても許されません。

[check_positivity](../lib/inductive.rb) のブロック内の `return` はメソッド全体を終了します。
`Nat → Nat` の場合、戻り値の `Nat` をさらに簡約すると予算が一つ余計に必要です。
表は [Lean 4.37.1](../tools/Limits.lean) と [Ruby](../tools/limit_probe.rb) で
同じ宣言を比較した結果です。拒否例では予算が一つ少ないとタイムアウトし、
表の予算に達すると両者が同じ引数番号と理由を報告します。

### 注釈を外すタイミング

`outParam` は型クラスの出力引数を示す注釈です。検査の順序を観察するため、
ここではコンストラクタの引数の型に付けてみます。`outParam (Nat → Tree)` は
簡約すれば `Nat → Tree` ですが、最初から注釈を捨てると、その簡約にかかる予算を見落とします。

```mermaid
flowchart LR
  A["コンストラクタの引数"] --> B["declared_domains に元の型を保存"]
  A --> C["fields に注釈を外した型を保存"]
  B --> D["宇宙と正値性を検査"]
  B --> E["再帰先を探す"]
  C --> F["局所変数 f の型を取得"]
  E --> G["帰納法の仮定を作る"]
  F --> G
```

[recursor_branch](../lib/recursor.rb) では同じ位置の二つの型を順に参照します。
宣言時の型から再帰先を見つけた後、変数 `f` の型から引数を取り出します。
公式版と Ruby 版で、注釈付きの `Nat` は 66、`Tree` は 74、
`Nat → Tree` は 88 heartbeat で受理されました。

## 160. 証明に含まれる自然数を取り出せるか

同じ命題の証明は、定義的等価性の判定で区別されません。もし `Hidden.mk 3` と
`Hidden.mk 5` から別々の自然数を取り出せたら、同じ証明を渡したのに計算結果が変わります。
次の三つの宣言で、生成される再帰子の型を比べてみましょう。

```lean
set_option inductive.autoPromoteIndices false
axiom transform : Nat → Nat

inductive Hidden : Prop where
  | mk (n : Nat) : Hidden

inductive Visible : Nat → Prop where
  | mk (n : Nat) : Visible n

inductive Mapped : Nat → Prop where
  | mk (n : Nat) : Mapped (transform n)

#check @Hidden.rec
#check @Visible.rec
#check @Mapped.rec
```

先頭の設定で、Lean が添字を共通パラメータに自動変換する処理を止めています。
出力の `motive` を見ると、`Visible.rec` だけが `Sort u_1` を返す関数を受け取れます。

`Visible n` なら、自然数 n は証明を調べる前から型に書かれています。
`Mapped (transform n)` から分かるのは変換後の値です。
変換が異なる入力を同じ値に写す可能性があるため、元の n を取り出せるとは限りません。

```mermaid
flowchart TD
  A["単独の命題でコンストラクタは一つ"] --> B["共通パラメータを除く全引数の型を調べる"]
  B --> C["証明以外の引数を集める"]
  C --> D{"各変数がそのまま結果の添字にあるか"}
  D -->|"はい、または該当する変数なし"| E["任意の Sort u に除去できる"]
  D -->|いいえ| F["除去先は Prop に限る"]
```

[small_elimination?](../lib/inductive.rb) の戻り値が `true` なら右側の制限が付きます。
Ruby の `filter_map` でデータを表す変数を集め、続く `any?` で一つでも添字にないかを調べます。
この二段階を一つの `any?` にまとめると、最初の非公開の値で探索が止まり、
後続の引数の検査に必要な計算予算が公式版とずれます。

| コンストラクタの引数と結果 | 再帰子の宇宙パラメータ数 | 最小 heartbeat |
| --- | ---: | ---: |
| 自然数を一つ隠す | 0 | 41 |
| 自然数を二つ隠す | 0 | 51 |
| 証明だけを受け取る | 1 | 41 |
| 自然数をそのまま添字にする | 1 | 61 |
| 変換した値を添字にする | 0 | 67 |
| outParam 付きの自然数を隠す | 0 | 66 |

この六つの宣言自体には宇宙パラメータがありません。表の 1 は除去先を選ぶために追加されたものです。
[公式版の試験](../tools/Limits.lean) と [Ruby 版の試験](../tools/limit_probe.rb) は、
生成後の再帰子の情報を読み、計算予算とは独立にこの数を照合します。

## 161. 登録後に Ruby の配列を書き換えるとどうなるか

Ruby では配列をメソッドに渡しても、中身は自動的にコピーされません。
次の例で、もし環境が入力の配列をそのまま保存していたら、
型検査を通った自然数 7 を後から `Sort 1` に差し替えられてしまいます。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

base = MiniLean::Prelude.new
body = nat(7)
env = base.add_decl_core(:definition, name: "answer", type: const("Nat"), value: body)
body.replace(sort(1))
p body                       # ["sort", 1]
p env.whnf(const("answer"))  # ["nat", 7]
p base.find_constant("answer") # nil
```

リポジトリのルートで実行できます。呼び出し元の配列は自由に編集できます。
[declaration_snapshot](../lib/environment.rb) は登録する宣言を複製し、
複製した配列・ハッシュ・文字列にだけ `freeze` を適用します。

```mermaid
flowchart TD
  A["入力の宣言"] --> B["配列や文字列を複製"]
  B --> C["複製を固定"]
  C --> D["add_decl_core で検査"]
  D -->|成功| E["新しい環境"]
  D -->|失敗| F["例外を返す"]
  E --> G["次の環境も登録済みの項を共有"]
  E --> H["find_constant は編集用のコピーを返す"]
  A --> I["入力は後から編集できる"]
```

たとえば `pi(t, t)` で同じ配列 t を二度参照しているとき、コピー先でも参照先は一つです。
その対応を Ruby の `Hash#compare_by_identity` で記録します。深い項を再帰呼び出しで
たどる代わりに、未処理の配列を `pending` に積み、取り出しながらコピーを埋めます。
これにより、共有された部分式を参照のたびに複製せずに済みます。

[信頼済み入力の登録](../lib/trusted_import.rb) にも同じ複製処理を使います。
ここでは通常の定義の型検査を省略するため、入力自体の正しさは呼び出し元が保証します。
直接環境を変更する `declare` などの教材用メソッドには、この複製処理はありません。

## 162. 型検査の結果を編集しても環境を変えない

同じ型の定数を何度も使うとき、検査器の内部では型を共有できます。
一方、Ruby の利用者が結果を調べるために配列の要素を取り出したり削ったりすると、
その配列を共有するすべての定数に影響が及びます。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

k = MiniLean::Prelude.new
succ = const("Nat.succ")
result = k.kernel_check(succ)
result.clear
p k.kernel_check(succ) # Nat → Nat の式が残る
```

```mermaid
flowchart LR
  A["環境に保存した型や本体"] --> B["infer と whnf が内部で共有"]
  B --> C["kernel_check が返す型"]
  B --> D["kernel_whnf が展開した本体"]
  B --> E["型エラーの詳細"]
  C --> F["共有関係を保って複製"]
  D --> F
  E --> F
  F --> G["呼び出し元で編集できる配列"]
```

[kernel_whnf](../lib/reduction.rb) が入力をそのまま返す場合は複製を省きます。
`equal?` で同じオブジェクトかどうかを確認するので、深い式を比較する必要もありません。
この場合、結果を編集すると呼び出し元の入力も変わります。

[回帰テスト](../test/sharing_test.rb) では、分岐した環境で型と本体の一部を削り、
型が合わない適用の例外からも関数の型を削ります。いずれの操作の後も、元の環境で
恒等関数の型を再取得できます。内部処理を直接呼ぶ `infer` と `whnf` は引き続き共有を前提とします。

## 163. ループに書き換えた再帰の深さを測る

`Nat.succ (Nat.succ Nat.zero)` と数値リテラルの 2 を比べてみます。
両辺から 1 を引くと `Nat.succ Nat.zero` と 1、さらに 1 を引くと `Nat.zero` と 0 になります。
公式カーネルは一段ごとに比較関数を呼び直すため、最初の比較は最後の比較が終わるまで残ります。

```mermaid
flowchart TD
  A["比較の開始時の深さを保存"] --> B["succ を二つ重ねた式と 2"]
  B -->|"enter で一段進む"| C["succ を一つ付けた式と 1"]
  C -->|"enter で一段進む"| D["Nat.zero と 0"]
  D --> E["一致"]
  B -->|"上限に達した場合"| F["DepthExceeded"]
  C -->|"上限に達した場合"| F
  E --> G["ensure で深さを復元"]
  F --> G
```

[compare_terms](../lib/reduction.rb) は次に比べる二項を `NextPair` として受け取り、
Ruby の同じループで処理します。[Budget](../lib/resources.rb) の `tick` は消費した
計算量だけを増やします。`enter` は深さの上限を確かめてから計算量と深さを増やします。
比較を抜けたときに戻すのは深さだけです。消費した計算量は残ります。

### 深い項の型検査と、深い項どうしの比較を分ける

[公式側の試験](../tools/Limits.lean) は、先に十分な予算で公理
`offsetWitness : ProbeAt (Nat.succ … Nat.zero)` を登録します。
次に上限を小さくして、`offsetWitness` を本体とする定義の型を `ProbeAt 14` などと指定します。
これで、深い項を最初に読み込むときの再帰と、比較するときの再帰を分けて測れます。

| maxRecDepth | 受理した最大の succ 数 | 最初に深さを超えた succ 数 |
| ---: | ---: | ---: |
| 1 | 13 | 14 |
| 2 | 29 | 30 |

表は [Ruby 側の試験](../tools/limit_probe.rb) と公式版で 8～33 段を比較した結果です。
上限には外側の関数適用を比べる処理も含まれるため、この境界は試験に使った宣言の形に依存します。

### 射影と適用が交互に現れる場合

次の二つの式は、どちらも x を 1 増やします。最初は箱から関数を取り出して適用し、
次は計算の結果を箱に入れて取り出します。

```text
(OffsetFn.mk Nat.succ).fn x
(OffsetNat.mk (Nat.succ x)).val
```

後者を 1,024 回重ねた項では、射影を処理する関数から適用を処理する関数へ、
そこから再び射影を処理する関数へと呼び出しが続きます。
[infer_chain](../lib/checker.rb) は適用と射影を同じ配列に積みます。

```mermaid
flowchart TD
  A["外側の式を読む"] --> B{"式の種類"}
  B -->|適用| C["関数の型と適用を積む"]
  B -->|射影| D["射影を積む"]
  C --> E["引数へ進む"]
  D --> F["射影の対象へ進む"]
  E --> B
  F --> B
  B -->|その他| G["内側の型を推論"]
  G --> H["最後に積んだ式から型を確定"]
```

両方の式で、上限 12 では深さ超過、128 では 1,024 と一致し 1,025 とは型不一致になります。
型不一致のメッセージを作る際も、深い配列を丸ごと文字列化するとスタックを使い切る場合があります。
[term_preview](../lib/diagnostics.rb) は表示を最大 16 層、128 ノードに制限します。
例外の `details` からは省略前の式を取得できます。

## 164. 関数側も引数側も深いときの型推論

Lean の `f x y` は `(f x) y` です。Ruby で `app(f, x, y)` と書くと、
内部では `["app", ["app", f, x], y]` になります。引数を増やすたびに左側が深くなります。
一方、`f (g x)` は右側にもう一つの適用を含みます。

```mermaid
flowchart TD
  A["(f x) y"] -->|関数側| B["f x"]
  A -->|引数側| C["y"]
  B -->|関数側| D["f"]
  B -->|引数側| E["x"]
  F["f (g x)"] -->|関数側| G["f"]
  F -->|引数側| H["g x"]
  H --> I["g"]
  H --> J["x"]
```

[infer_chain](../lib/checker.rb) の `pending` は、子の型が分かった後に再開する処理を
積む配列です。最後に積んだものを `pop` で取り出します。`actual` には直前に求めた型が入ります。

| 再開する処理 | 受け取る型 | 次に行うこと |
| --- | --- | --- |
| `:function` | 関数の型 | Π であることを確認し、引数の検査へ進む |
| `:argument` | 引数の型 | Π の定義域と比較し、結果の型に引数を代入する |
| `:projection` | 射影対象の型 | 指定されたフィールドの型を求める |

たとえば `f : (α : Type) → α → α` に `Nat` と 7 を渡すと、
最初の `:argument` で α を `Nat` に置き換えた結果は `Nat → Nat` です。
この型を外側の `:function` が受け取り、次の `:argument` で 7 の型を確認します。
もし f が自然数なら、引数を調べる前に最初の適用で `funExpected` を返します。

[公式版との比較](../tools/Limits.lean) では自然数を 15、16、31、32、1,024 個受け取る
関数をそれぞれ宣言し、深さ上限 1、2、128 で適用を検査します。
上限 1 では 15 個まで、上限 2 では 31 個まで通り、上限 128 では 1,024 個でも通ります。
Ruby のスタック使用量を抑えながら、カーネルが数える深さは第163章と同じ方法で維持します。

## 165. 注釈の中にある式を検査する

注釈 `mdata` は式に追加情報を付けます。たとえば `Nat.succ (注釈 0)` の引数の型は
0 と同じ `Nat` です。型が変わらなくても、カーネルは注釈から中身へ降りるときに
再帰の深さを一段使います。

```mermaid
flowchart TD
  A["Nat.succ に注釈付きの式を渡す"] --> B["関数の型 Nat → Nat を確認"]
  B --> C["引数の照合を保留"]
  C --> D["注釈の型の記録を保留"]
  D --> E["中身の型 Nat を取得"]
  E --> F["注釈にも Nat を記録"]
  F --> G["引数の型を Nat と照合"]
  G --> H["適用全体の型 Nat を返す"]
```

以前の実装では、適用だけが連続する場合と注釈だけが連続する場合に、それぞれ専用のループを
使っていました。両者が交互に現れると、ループを切り替えるたびに Ruby の呼び出しが増えます。
そこで [infer_chain](../lib/checker.rb) の配列に注釈の処理も積むようにしました。

| 保留する処理 | 子の型が分かった後の動作 |
| --- | --- |
| `:metadata` | 中身の型をそのまま注釈付きの式にも記録する |
| `:instantiate` | 検査済みの関数の型に、引数を順に代入する |

後者は検査済みの式から型だけを取り出すときに使います。
[known_application_result](../lib/reduction.rb) は Π の列が見えている間は引数を集め、
続きの型を簡約する必要が生じた時点でまとめて代入します。
新しい宣言の型検査では、第164章の `:function` と `:argument` で各引数を検査します。

[比較試験](../tools/Limits.lean) では、0 に「注釈を付けてから `Nat.succ` を適用する」
操作を繰り返します。深さ上限 1 では 7 回まで通り、8 回で深さ超過になります。
上限 256 なら 1,024 回でも通ります。[回帰テスト](../test/resource_test.rb) では、
射影と注釈を交互に重ねた式も両方の推論経路で確認します。

## 166. let を抜けたとき、どの変数が見えるか

次の式の丸括弧の中では `outer` と `inner` が見えます。
丸括弧の外にある引数 `outer` を調べるときには、もう `inner` は見えません。

```lean
#check (let outer : Nat := 0
        (let inner : Type := Nat
         (Nat.succ : inner → Nat)) outer)
```

Ruby の式では引数の `outer` を `var(0)` と書きます。この 0 は直近の束縛を指します。
もし関数側の検査が終わっても内側の文脈が残っていたら、引数が `inner` を指し、
`Nat.succ` に自然数の代わりに型を渡したことになります。

```mermaid
flowchart TD
  A["outer を開く"] --> B["関数側の let に入る"]
  B --> C["outer が見える文脈を保存"]
  C --> D["inner を開いて Nat.succ の型を調べる"]
  D --> E["inner を閉じ、保存した文脈に戻す"]
  E --> F["引数の var 0 は outer を指す"]
  F --> G["引数の型 Nat を確認し、outer を閉じる"]
```

[infer_chain](../lib/checker.rb) は `:close_lets` と一緒に、元の式、開いた定義の列、
外側の文脈を保存します。内側の式の型が分かると、その型が依存する定義だけを残し、
外側の文脈に戻してから検査結果をキャッシュします。
[文脈のテスト](../test/context_test.rb) は、丸括弧の内外で別々に型エラーを起こし、
診断に残る変数名も確認します。

### 連続する let と、加算を挟む let

連続する定義は [open_definitions](../lib/context.rb) が同じグループとして扱います。
間に関数適用がある場合は、各段でその適用の検査を待つ必要があります。
[公式比較](../tools/Limits.lean) では、0 から始めて
`let x := 1; Nat.add x (前の式)` という形を繰り返します。
深さ上限 1 では 7 段が通り、8 段で深さ超過になります。上限 256 なら 1,024 段でも通ります。

## 167. 関数型のどちら側に入れ子があるか

`Nat → Nat → Nat` は `Nat → (Nat → Nat)` と読みます。二つの自然数を順に受け取る関数です。
一方、`(Nat → Nat) → Nat` は関数を一つ受け取ります。Π の検査でもこの違いが現れます。

```mermaid
flowchart TD
  A["Π または λ を読む"] --> B["引数の型を外側の文脈で検査"]
  B --> C["引数を局所文脈に追加"]
  C --> D{"本体も同じ種類の束縛か"}
  D -->|はい| B
  D -->|いいえ| E["本体の型を求める"]
  E --> F{"束縛の種類"}
  F -->|Π| G["内側から imax で宇宙を計算"]
  F -->|λ| H["内側から Π を組み立てる"]
  G --> I["外側の文脈に戻る"]
  H --> I
```

[infer_chain](../lib/checker.rb) は、戻り値側に連続する Π を一つの `BinderGroup` にまとめます。
引数の型が Π なら、その型を調べ終えるまで外側の検査は待ちます。
戻り値側でも途中に注釈があれば、そこで一度グループを閉じる準備をして、
注釈の中の Π は別のグループとして検査します。

| 作り方 | 深さ上限 1 で通る最大段数 | 上限 2 で通る最大段数 |
| --- | ---: | ---: |
| 前の型を引数にして `前の型 → Nat` を作る | 15 | 31 |
| 前の型に注釈を付けて `Nat → 注釈付きの型` を作る | 7 | 15 |

[公式比較](../tools/Limits.lean) の出発点はどちらも `Nat` です。上限 256 では両方とも
1,024 段で受理されます。[Ruby のテスト](../test/resource_test.rb) では λ も調べます。
`fun (α : Type) (x : α) => … x` の途中に自然数の引数を 1,024 個挟むと、
本体の x は `#1024`、その型 α はさらに一つ外の `#1025` を指します。
型を組み立てた後も、この参照先を確認します。

## 168. 型のキャッシュで変数番号をいつ調整するか

第167章のラムダ式では、一番内側から外側へ戻るごとに、残っている束縛の数が変わります。
同じ x を指していても、ある文脈では `#1`、別の文脈では `#2` と表します。
この差を埋めるために式全体を毎回作り直すと、深い式では同じ部分を何度もたどることになります。

そこで、変数番号を変更しても式の木の高さは変わらないことを利用します。
たとえば `#1` と `#2` の高さはどちらも 1 です。`Nat.succ #1` は高さ 2 なので、
前の二つと変数番号を調整して比較する必要がありません。

```mermaid
flowchart TD
  A["外の束縛を参照する式"] --> B{"同じ高さで保存した型があるか"}
  B -->|ない| C["推論後に式・文脈・型をそのまま保存"]
  B -->|最初の一件だけ| D{"同じ文脈で式も一致するか"}
  D -->|はい| E["型を返す"]
  D -->|いいえ| F["最初の一件を親の文脈に合わせて登録"]
  B -->|すでに索引を作った| G["式と文脈の両方で検索"]
  F --> G
  G --> H["見つかれば変数番号を戻し、なければ推論"]
```

[TermIndex](../lib/term_index.rb) は束縛名を除いた形に番号を付けるときに高さも記録します。
[ComparisonCache](../lib/comparison_cache.rb) は検査済みの項と通常の型推論で別の表を使い、
各表で高さごとに最初の一件を `FirstType` として保持します。
高さの一致だけで型を返すことはありません。たとえば同じ文脈の `#0` と `#1` には
異なる型を割り当てられます。この区別は [テスト](../test/comparison_cache_test.rb) で確認できます。

### Ruby の処理量とカーネルの計算予算を分けて測る

リポジトリのルートで次のコードを実行できます。配列の構築は計測の前に済ませます。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

k = MiniLean::Prelude.new
n = const("Nat")
[128, 256, 512, 1024].each do |depth|
  body = depth.times.reduce(var(depth)) { |t, _| lam(n, ["mdata", {}, t]) }
  term = lam(sort(1), lam(var(0), body))
  before = GC.stat(:total_allocated_objects)
  k.with_limits do |budget|
    k.kernel_check(term)
    p [depth, GC.stat(:total_allocated_objects) - before, budget.steps]
  end
end
```

| 引数の段数 | 変更前の生成数 | 変更後の生成数 | 両版の heartbeat |
| ---: | ---: | ---: | ---: |
| 128 | 573,751 | 3,362 | 387 |
| 256 | 2,277,856 | 6,540 | 771 |
| 512 | 9,077,695 | 12,943 | 1,539 |

生成数は開発環境での一回の実測値で、Ruby のバージョンや実行条件で変わります。
この例は異なる高さの式が続くため効果が大きく、同じ高さに多数の候補が集まる式では
従来どおり文脈の調整が必要です。

## 169. let の変数はいつから使えるか

同じ名前を使う二つの `let` を考えます。

```lean
#eval (let x : Nat := 7
       let x : Nat := Nat.succ x
       x)
```

結果は 8 です。二行目の右辺にある x は、一行目で定義した 7 を指します。
二行目の x が使えるのは、その右辺を検査し終えた後です。
型の中にも値の中にも別の `let` が入るため、どの検査が終わったかを記録する必要があります。

```mermaid
flowchart TD
  A["let x : T := v を読む"] --> B["現在の文脈で T の型を求める"]
  B --> C["let_type で Sort を確認"]
  C --> D["同じ文脈で v の型を求める"]
  D --> E{"let_value で T と一致するか"}
  E -->|いいえ| F["x を追加する前の文脈で型エラー"]
  E -->|はい| G["x と型と値を文脈に追加"]
  G --> H{"直後も let か"}
  H -->|はい| A
  H -->|いいえ| I["本体の型を求め、close_lets で閉じる"]
```

[infer_chain](../lib/checker.rb) は `:let_type` と `:let_value` を順に処理します。
[extend_definition](../lib/context.rb) が変数を追加するのは照合が成功した後です。
検査済みの式から型だけを求める経路では、定義を順に開いて本体に進みます。

### 型に入れ子がある場合と値に入れ子がある場合

[公式比較](../tools/Limits.lean) は下表の式を繰り返し組み立てます。
各段の x はその段で新たに導入される変数です。

| 出発点 | 次の式 | 深さ上限 1 で通る最大段数 | 上限 2 で通る最大段数 |
| --- | --- | ---: | ---: |
| 値 v が 0 | `let x : Nat := v; x` | 15 | 31 |
| 型 T が Nat | `let x : T := 0; Nat` | 14 | 30 |

下段では、0 の型である `Nat` と、局所定義を含む T が定義的に等しいかも調べます。
両方とも深さ上限 256 で 1,024 段まで受理されることを確認しました。
[エラーのテスト](../test/context_test.rb) では、値の内側で型が合わなかったとき、
その時点で検査を終えていた外側の変数だけが診断に残ることを確かめます。

## 170. 関数の引数がまた関数だったら

次の定義を検査するとき、宣言に書いた型と、右辺のラムダ式から推論した型を比較します。

```lean
def ProbeNat : Type := Nat
def domainEq : (Nat → Nat) → Nat :=
  fun (_ : ProbeNat → Nat) => 0
```

Ruby の `pi(domain, body)` は矢印一本を表します。まず左の枝に降ります。
このとき、まだ見ていない右の枝と、その時点の局所変数の一覧を `pending` に積みます。

```mermaid
flowchart TD
  A["外側の関数型を比較"] --> B["引数型の Nat → Nat と ProbeNat → Nat"]
  A -. 保留 .-> E["外側の戻り値 Nat と Nat"]
  B --> C["ProbeNat の定義を開くと Nat"]
  C --> D["内側の戻り値 Nat と Nat"]
  D -->|内側の一致を記録し、保留を一つ取り出す| E
  E --> F["比較成功"]
```

内側の戻り値を片方だけ `Bool` に変えると、下から二つ目の比較で失敗します。
引数が一致した時点で関数型全体を一致済みと記録すると、この違いを見落とします。
[compare_binders](../lib/reduction.rb) の `remember_equal` は本体の比較が成功した後にあります。

実装を追うときは、Ruby の配列 `pending` と、Lean の深さ制限を再現する `@budget` を区別してください。
前者は次に調べる場所を覚えます。後者は引数型の比較に入るときに一段進み、
元の関数の本体に戻るときに保存した値に戻ります。処理をループに変えても深さ制限は残ります。

## 171. 関数型の間に注釈があるとき

Lean の項には、式についての補足情報を持つ `mdata` という節があります。
たとえば `Nat → (Nat → Nat)` の括弧の中だけに注釈を付けると、Ruby の配列では次の形です。

```ruby
n = const("Nat")
pi(n, ["mdata", { flag: true }, pi(n, n)])
```

一番右の `n` だけを `const("ProbeNat")` に置き換えた式と比べてみましょう。
矢印が二つ続く場合、比較器は同じループで引数を順に開きます。
今回は注釈でいったん矢印の列が途切れます。

```mermaid
flowchart TD
  A[":binder 外側の引数型は両方 Nat"] --> B[":body 右辺の引数型を局所文脈に追加"]
  B --> C[":compare 両辺とも mdata"]
  C --> D[":compare 注釈の中は両辺とも pi"]
  D --> E[":binder と :body で内側の矢印を開く"]
  E --> F{"Nat と ProbeNat は等しいか"}
  F -->|はい| G[":finish 内側の pi の一致を記録"]
  G --> H[":finish 注釈付きの式の一致を記録"]
  F -->|いいえ| I["残りの仕事を破棄して false"]
```

`pending` は Ruby の配列です。`<<` で最後に積んだ仕事を `pop` で先に取り出すので、
コードには `:finish` を積む行が中身を比較する行よりも先に現れます。
矢印と注釈を交互に1,024段重ねた場合も、この配列を使って戻る順番を覚えます。
深さ上限2では公式版と同様に止まり、256では引数側・本体側ともに比較が完了します。

## 172. 関数適用の比較から、次の引数へ戻る

計算規則のない関数 `combine : Nat → Nat → Nat` を考えます。
次の二つの式を左から比較すると、どこで違いが見つかるでしょうか。

```lean
combine (combine 0 0) 0
combine (combine Nat.zero 0) 1
```

内側の `0` と `Nat.zero` は同じ自然数です。内側の比較を終えたら、
外側の第2引数である `0` と `1` に戻る必要があります。

```mermaid
flowchart TD
  A["外側の combine が一致"] --> B["第1引数の比較を開始"]
  B -. 残りを保存 .-> C["外側の第2引数は 0 と 1"]
  B --> D["内側の combine が一致"]
  D --> E["0 と Nat.zero が一致"]
  E --> F["0 と 0 が一致"]
  F -->|保存した位置に戻る| C
  C --> G["引数だけでは一致を示せない"]
  G --> H["適用式全体に使える規則を調べる"]
  H --> I["今回は結果が Nat なので不一致"]
```

[compare_terms](../lib/reduction.rb) の `ApplicationPair` は、元の適用式と未検査の引数の組を持ちます。
左右の引数を `zip` で組にして逆順に並べると、`pop` で第1引数から取り出せます。
`ComparisonFrame` には、現在比較中の引数と、そこから戻ったときに復元する深さを保存します。

最後に適用式全体を調べる理由は、結果の型によっては引数が違っても一致するためです。
たとえばフィールドのない構造体 `One` と関数 `toOne : Nat → One` なら、
`toOne 0` と `toOne 1` は単元型の規則で一致します。
[単元型のテスト](../test/context_test.rb) と [深い適用のテスト](../test/resource_test.rb) を読み比べてください。

## 173. 引数に注釈が付いたら、どこへ戻るか

関数 `f : Nat → Nat` の引数に注釈を付けてから、もう一度同じ処理をしてみます。
次の Ruby コードでは `tag` が注釈を一枚付けます。

```ruby
tag = ->(term) { ["mdata", { flag: true }, term] }
left  = app(f, tag.call(app(f, tag.call(nat(0)))))
right = app(f, tag.call(app(f, tag.call(const("Nat.zero")))))
```

第172節の比較器が引数を見るたびに、今度は注釈が一枚現れます。注釈を開くたびに
Ruby のメソッドを呼び直すと、関数適用だけをループにしても呼び出しが積み重なります。
そこで [compare_terms](../lib/reduction.rb) は両方の処理で同じ配列 `pending` を使います。

```mermaid
flowchart TD
  A["左右の項を見る"] --> B{"次に比較するものは？"}
  B -->|同じ関数の引数| C["元の適用式と残りの引数を保存"]
  B -->|両側に注釈| D["application に nil を入れて保存"]
  C --> A
  D --> A
  B -->|0 と Nat.zero| E["一致"]
  E --> F["最後に保存した比較を取り出す"]
  F --> G{"application は nil か"}
  G -->|はい| H["中身の結果をそのまま返す"]
  G -->|いいえ| I["残りの引数があれば次へ進む"]
```

上の例で配列に積む順序は「外側の適用、注釈、内側の適用、注釈」です。
取り出す順序はその逆です。`nil` は注釈の中に続きの引数がないことを表します。
失敗した場合も注釈の中身の結果をそのまま一段外へ伝えます。

外側が射影なら、その時点で判定を終えない場合があります。たとえば
`(1, 2)` と `(1, 3)` は異なりますが、第1要素を取り出せばどちらも `1` です。
[射影のテスト](../test/delta_test.rb) では両方のペアに注釈を付け、
第1要素が違う場合と第2要素だけが違う場合を区別しています。

## 174. 帰納型に二つの誤りがあるとき

次の Ruby コードには二つの誤りがあります。共通引数が一つあると指定しているのに、
型は引数を取らない `Type` です。さらに、宇宙パラメータの名前 `u` が重複しています。

```ruby
checker = MiniLean::Prelude.new
checker.add_decl_core(:inductive,
  families: { "ChoiceTest" => [sort(1), {}] },
  parameters: 1, levels: %i[u u])
```

どちらの誤りを先に直すよう求められるでしょうか。公式版の
[inductive.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/inductive.cpp)
では、入れ子の帰納型を処理する準備として、最初の型から共通引数を取り出します。
この例では宇宙名を調べる前に、共通引数の個数が合わないと分かります。

```mermaid
flowchart TD
  A["閉じた宣言か、予約名や再帰出現に問題がないかを確認"] --> B{"型が一つ以上あるか"}
  B -->|いいえ| C["空の相互帰納型を拒否"]
  B -->|はい| D{"先頭から指定個数の Π を開けるか"}
  D -->|いいえ| E["共通引数の個数が不正"]
  D -->|はい| J{"各構成子にも指定個数の Π があるか"}
  J -->|いいえ| E
  J -->|はい| K["入れ子の型を探し、局所変数の持ち出しを検査"]
  K --> F{"宇宙名が重複しているか"}
  F -->|はい| G["重複した名前を報告"]
  F -->|いいえ| H["各型の検査へ"]
```

コードの `sort(1)` を `pi(sort(1), sort(1))` に変えると、最初の Π を開けるので
今度は `u` の重複が報告されます。この Π 全体を `mdata` で包むと再び個数のエラーです。
この段階では弱頭簡約を行わず、式の先頭に Π が見えているかを調べるためです。

実装は [common_parameters](../lib/inductive.rb) から [telescope](../lib/binders.rb) を
`limit: count` 付きで呼びます。たとえば `T : Type → Nat → Type` で共通引数が一つなら、
ここで開くのは最初の `Type` だけです。後ろの `Nat` は添字として、型を検査するときに開きます。

### コンストラクタの引数はいつ調べるか

今度は型の側を `pi(sort(1), sort(1))` に直し、コンストラクタを一つ追加します。
宇宙名は重複したままにして、コンストラクタの型だけを変えます。

| コンストラクタの型 | 最初に報告する誤り |
| --- | --- |
| `Nat` | 共通引数が足りない |
| 注釈で全体を包んだ `Type → Nat` | 共通引数が足りない |
| `Type → Nat` | 宇宙名が重複している |

最後の行でも戻り値 `Nat` は宣言中の型と異なります。ここでは Π を一つ開けたので、
戻り値を検査する前に宇宙名の重複が見つかります。
[discover_containers](../lib/nested.rb) の段階で必要なのは親の名前と式の形だけです。
補助型を含む相互帰納型の検査後、`restore_nested` が容器に親を適用した式の型を検査します。

## 175. 登録に失敗したとき、例外からは何が見えるか

二つの帰納型 `SnapA` と `SnapB` を同時に登録します。ここでは意図的に、
二つ目のコンストラクタに、自動生成される再帰子と同じ `SnapB.rec` という名前を付けます。

```ruby
require_relative "lib/prelude"
include MiniLean::Terms

checker = MiniLean::Prelude.new
families = {
  "SnapA" => [sort(1), { "SnapA.mk" => const("SnapA") }],
  "SnapB" => [sort(1), { "SnapB.rec" => const("SnapB") }]
}
begin
  checker.add_decl_core(:inductive, families: families)
rescue MiniLean::Error => error
  failed, name = error.kernel_arguments
  p [error.kind, name]                        # [:alreadyDeclared, "SnapB.rec"]
  p failed.constant_info("SnapA.rec").kind    # :recursor
  p failed.constant_info("SnapB.rec").kind    # :constructor
  p checker.find_constant("SnapA")            # nil
end
```

名前の末尾だけでは宣言の種類は分かりません。どちらが先に登録されたかを追ってみましょう。

```mermaid
flowchart TD
  A["呼び出し元の環境"] -->|複製| B["SnapA と SnapB の型を登録"]
  B --> C["構成子 SnapA.mk と SnapB.rec を登録"]
  C --> D["再帰子 SnapA.rec を登録"]
  D --> E["次の再帰子 SnapB.rec は名前が衝突"]
  E -->|取り消す前に複製| F["例外の環境には登録できた5件が残る"]
  E -->|仮登録を取り消す| G["呼び出し元には追加されない"]
```

[inductive](../lib/inductive.rb) の `rescue` 節で失敗時の環境を複製し、
`ensure` 節で仮登録を取り消します。`describe_partial_group` は複製した側だけで動きます。
登録できた名前を `added` に集め、型、コンストラクタ、再帰子の順に一度ずつ取り出します。
このため二度目に現れた `SnapB.rec` が最初の登録情報を上書きすることはありません。

例外の種類ごとに渡される情報は [kernel_arguments](../lib/diagnostics.rb) で確認できます。
たとえば `alreadyDeclared` は環境と名前を持ち、`other` はメッセージだけを持ちます。

## 176. 入れ子の型に補助再帰子はいくつ必要か

次の二つの型はどちらも型引数を一つ取ります。`ProbeBox.mk` はその型の値を一つ受け取り、
`ProbePhantom.mk` は値を受け取りません。

```lean
inductive ProbePhantom (α : Type) where
  | mk

inductive ProbeBox (α : Type) where
  | mk (value : α)
```

木のコンストラクタが `ProbePhantom (List QueueTree)` を受け取るとします。
木を再帰的に処理するとき、`ProbePhantom.mk` を開いても子のリストは出てきません。
そこで必要な補助再帰子は `ProbePhantom` 用の一つです。同じ場所に
`ProbeBox (List QueueTree)` を使うと、今度は値としてリストが現れるので
`List` 用の補助再帰子も必要です。

### 二つのフィールドを左から調べる

Lean 4.37.1 では、この例で `sizeOf` の定理の自動生成が失敗します。
再帰子を調べるため、この宣言に限って定理の生成を止めます。

```lean
set_option genSizeOfSpec false in
inductive QueueTree where
  | mk (children : ProbeBox (List QueueTree)) (marker : ProbePhantom QueueTree)

#check QueueTree.rec_1
#check QueueTree.rec_2
#check QueueTree.rec_3
```

```mermaid
flowchart TD
  A["QueueTree.mk の引数を左から読む"] --> B["1. ProbeBox を列に加える"]
  B --> C["2. ProbePhantom を列に加える"]
  C --> D["ProbeBox.mk の value は List QueueTree"]
  D --> E["3. List を列の末尾に加える"]
  E --> F["ProbePhantom.mk にはフィールドがない"]
  F --> G["List.cons の末尾は既に見た List QueueTree"]
  G --> H["補助再帰子は3個で確定"]
```

| 生成順 | 名前 | 計算規則を持つコンストラクタ |
| --- | --- | --- |
| 1 | `QueueTree.rec_1` | `ProbeBox.mk` |
| 2 | `QueueTree.rec_2` | `ProbePhantom.mk` |
| 3 | `QueueTree.rec_3` | `List.nil`、`List.cons` |

[find_containers](../lib/nested.rb) の `:prune` は、その部分式の子を今は調べないという指示です。
Ruby の `Array#each` は、同じ配列の末尾に追加した要素にも順番に進みます。
`discover_containers` の `containers.each` がこの性質を使い、見つけた順に容器の構成子を調べます。
すでに列にある型を追加しないので、`List.cons` の末尾を何度もたどることはありません。

この個数は宣言の受理にも影響します。`QueueTree.rec_2` が既に使われている環境では、
フィールドが `ProbePhantom (List QueueTree)` 一つだけなら登録できます。
`ProbeBox (List QueueTree)` 一つの場合は二つ目の名前が衝突し、登録に失敗します。

### 名前が衝突したときに見える宣言

検査の途中と、検査済みの再帰子を公開するときとでは、エラーに記録する環境が異なります。
次の図は `QueueTree.rec_2` という公理が最初からある場合です。

```mermaid
flowchart TD
  A["一時環境で木、箱、リストを検査"] --> B["補助型と補助構成子を取り除く"]
  B --> C["元の型に戻した QueueTree、mk、rec を登録"]
  C --> D["箱の再帰子 rec_1 を登録"]
  D --> E["リストの再帰子 rec_2 が既存の公理と衝突"]
  E --> F["例外の環境には rec_1 と既存の公理が残る"]
  E --> G["呼び出し元には既存の公理だけが残る"]
```

[detach_nested_declarations](../lib/nested.rb) は今回作った補助型の名前を一つずつ使って
宣言を取り除き、再帰子の型と規則を Ruby のハッシュに退避します。
同じ接頭辞を持つ既存の宣言はそのままです。
`ruby tools/parameter_probe.rb` の `PARAM occupied` 行では、公式版と Ruby 版で
12 個の名前を照会し、宣言の種類と未登録を示す `-` が一致するか検査します。

## 177. 添字が別名の中にある箱

木の子を箱に入れます。箱には、中身の型を表す共通引数 `α` と、自然数の添字があります。
この例では箱を作ると添字が必ず `0` になります。

```lean
inductive IndexBox (α : Type) : Nat → Type where
  | mk (x : α) : IndexBox α 0

inductive IndexTree where
  | leaf
  | mk (box : IndexBox IndexTree 0)

noncomputable def readLeaf (t : IndexTree) : Nat :=
  IndexTree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Nat)
    7 (fun _ ih => ih) (fun _ ih => ih) t

#reduce readLeaf (.mk (.mk .leaf))
```

Lean 4.37.1 のコード生成器はこの再帰子の直接呼び出しに対応していないため、
`noncomputable` を付けています。カーネルの簡約規則を使う `#reduce` で結果の `7` を確認できます。

```mermaid
flowchart TD
  A["IndexTree.rec が木の mk を開く"] --> B["IndexTree.rec_1 が添字 0 の箱を開く"]
  B --> C["IndexTree.rec が leaf に到達"]
  C -->|葉の分岐は 7| D["箱の分岐が ih を返す"]
  D -->|7| E["木の分岐も ih を返す"]
  E --> F["結果は 7"]
```

`motive_1` は木を一つ受け取ります。`motive_2` が二引数なのは、箱の値を受け取る前に
その添字を受け取るためです。上の二つの `fun _ ih => ih` は、それぞれ箱と木に対する
再帰計算の結果をそのまま返します。

### どこで添字を数えるか

公式比較では `Nat → Type` を別名 `ProbeIndexAlias` で置き換えた宣言も直接カーネルに渡します。
Ruby で `IndexBox IndexTree` の型を調べた時点では、目の前にあるのは定数の名前です。
[family_indices](../lib/inductive.rb) は `whnf` で別名を開き、現れた Π を一つ数えます。
さらにその本体を簡約し、最後の `Sort` が木と同じ宇宙にあることを確認します。
[補助型の組み立て](../lib/nested.rb) でもこの手順を使うので、通常の帰納型と同じ条件で検査できます。

## 178. 射影を比べたあと、何を覚えておくか

`ProbeNat` は `Nat` の別名です。型を二つ持つレコードを作り、
`namedPair = ⟨ProbeNat, ProbeNat⟩` と `concretePair = ⟨Nat, Nat⟩` とします。
次の二つの関数型を、まず引数、次に戻り値の順で比べてみましょう。

```text
namedPair.first    → namedPair.second
concretePair.first → concretePair.second
```

```mermaid
flowchart TD
  A["first 同士を比較"] --> B["レコードを展開し、先頭の型を取り出す"]
  B --> C["ProbeNat を展開すると Nat"]
  C --> D["first 同士の一致を記録"]
  D --> E["second 同士を比較"]
  E --> F{"取り出した型は同じ表記か"}
  F -->|"ProbeNat と Nat"| G["もう一度別名を展開"]
  F -->|"Nat と Nat"| H["そのまま一致"]
  G --> I["関数型が一致"]
  H --> I
```

Ruby の Hash に保存するキーを考えると、二度目の展開が必要な理由が分かります。
最初のキーは、同じ文脈にある `namedPair.first` と `concretePair.first` の組です。
途中で取り出した `ProbeNat` と `Nat` の組はキーに追加しません。
[compare_projection_parts](../lib/delta.rb) は既知の一致を読み、
見つからなければ [compare_terms](../lib/reduction.rb) で比較します。
外側の `equal_terms?` に戻ったときに射影の組を記録します。

二番目の型だけを `Nat` に変えた `mixedPair` でも同じ実験ができます。
公式版で宣言全体が通る最小予算は `namedPair` で60、`mixedPair` で55です。
この差はこの例での実測値です。一般に別名一つの展開が常に5を消費するわけではありません。

## 179. フィールドがない値をどう比べるか

次の Lean の宣言では、`ProbeUnit` のコンストラクタは一つで、フィールドはありません。
値を区別する情報がないため、カーネルは二つの値が同じ型に属すると確認できれば、
その値を定義上等しいと判定できます。名前の異なる公理でもこの規則が働きます。

```lean
structure ProbeUnit where
def UnitAlias := ProbeUnit
axiom unitB : UnitAlias
axiom unitC : UnitAlias
axiom UnitIndex : UnitAlias → Type
```

たとえば `UnitIndex unitC → UnitAlias` と `UnitIndex unitB → ProbeUnit` を比べます。
引数型を比べる途中と、戻り値の型を比べるときの二度、同じ別名が登場します。

```mermaid
flowchart TD
  A["引数型の比較"] --> B["unitC と unitB を比較"]
  B --> C["左の型を弱頭正規形にする<br/>UnitAlias → ProbeUnit"]
  C --> D{"コンストラクタが一つで<br/>非再帰かつフィールドなし？"}
  D -->|はい| E["NextPair に左の ProbeUnit と右の UnitAlias を渡す"]
  D -->|いいえ| F["この規則は使えない"]
  E --> G["型が一致するので unitC と unitB の一致を記録"]
  G --> H["戻り値の比較で UnitAlias を改めて展開"]
```

[unit_like_types](../lib/reduction.rb) の戻り値を Ruby のデバッガで見ると、
`NextPair` には次に比べる二つの式が入っています。`compare_terms` のループは、
いまの比較を続けたまま、対象を値から型に切り替えます。
ここで `equal_terms?` を呼ぶと、型の組にも独立した成功記録が残り、
図の最後の展開を飛ばしてしまいます。

この違いを観察するには、`unitB` と `unitC` の**両方**を `UnitAlias` で宣言するのがポイントです。
片方を `ProbeUnit` で宣言すると、`UnitIndex` にその値を渡せるか検査する時点で
別名と本名の一致が記録されるため、後の比較でどちらの実装もその記録を使えます。

## 180. 射影を4,096段重ねると何が積み上がるか

[比較用の Lean コード](../tools/Regular.lean) では、自然数を一つ持つ
`ProbeWrap` と、同じレコードを作る二つの関数 `boxA` と `boxB` を定義します。
次の式の `.x` は、カーネルに直接渡す射影 `mkProj` を読みやすく書いたものです。

```text
左   (boxA (boxA 0).x).x
右   (boxB (boxB Nat.zero).x).x
```

外側の関数名が違うので、まず両方の定義を開きます。現れたコンストラクタの
フィールドを取り出すと、同じ形の比較がもう一段残っています。

```mermaid
flowchart TD
  A["外側の射影を比べる"] --> B["boxA と boxB を展開"]
  B --> C["フィールドにある内側の射影を比べる"]
  C --> D["もう一度両方を展開し、0 と Nat.zero を比較"]
  D -->|一致| E["内側の比較が成功"]
  E --> F["外側の比較も成功"]
  C -. "比較が失敗した場合" .-> G["外側へ戻り、射影の対象をさらに簡約してみる"]
```

図の点線があるため、内側を調べている間も外側の処理に戻れるようにしておきます。
Ruby ではこの呼び出しをそのまま重ねると、Lean の深さ制限に達する前に
Ruby のスタックを使い切ることがあります。

[compare_projection_parts](../lib/delta.rb) は、既知の一致を確認したあとに
[with_comparison_branch](../lib/comparison_cache.rb) を使います。
引数と射影の比較を合わせて16段ごとに、続きの処理を新しい `Fiber` で実行します。
親は `resume` の位置で子の結果を待ちます。同じ検査器を使うので、
計算予算や中断の判定はそのまま続きます。例外が起きても `ensure` が
呼び出し前の段数に戻します。

## 181. 宇宙レベルの名前はどちらが先か

`max u v` と `max v u` を同じ形にそろえるには、どちらを先に置くか決める必要があります。
ここでの「先」は正規化した式の中での位置です。宇宙の高さを表す大小関係とは別です。

Lean の `Name` は、無名の根に数値か文字列を一つずつ付けたものです。
`a.2` の末尾は数値、`a.«2»` の末尾は文字列です。`«a.b»` の点は文字列の一部です。

### カーネルは根から比較する

Lean 4.37.1 のカーネルは [name::cmp_core](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/util/name.cpp)
で根に近い成分から比較します。各位置で数値を文字列より先に置き、
種類が同じなら値を比べます。共通部分の後で片方の名前が終われば、短い方が先です。
したがって `a.a` は `z` より先です。

この順序は宣言の型検査にも影響します。`x = succ z`、`y = succ a.a` とします。
`y` は必ず正なので、`imax x y` を正規化すると `max x y` が生まれます。
[カーネルの正規化](../lib/levels.rb) は、この新しい max を再び並べ替えません。

```mermaid
flowchart TD
  A["推論した型 Sort (max x y)"] --> B["名前の順に並べて Sort (max y x)"]
  C["宣言した型 Sort (imax x y)"] --> D["右が正なので Sort (max x y)"]
  B --> E["並びが異なり型不一致"]
  D --> E
```

```ruby
require_relative "lib/checker"
include MiniLean::Terms
k = MiniLean::Checker.new
x, y = %i[z a.a].map { |name| [:succ, name] }
source = sort([:max, x, y])
p k.kernel_is_def_eq?(source, sort([:imax, x, y])) # false
p k.kernel_is_def_eq?(source, sort([:imax, y, x])) # true
```

### Lean の Level.normalize で使う順序

Lean で直接呼べる `Level.normalize` は別の順序を使います。
次の図はこの関数のための比較です。カーネルでの受理を判定するには
`Kernel.isDefEq` や `addDeclCore` で確認する必要があります。

```mermaid
flowchart TD
  A["二つの名前"] --> B{"末尾の種類は同じ？"}
  B -->|違う| C["無名、数値、文字列の順"]
  B -->|同じ| D{"両方とも無名？"}
  D -->|はい| E["一致"]
  D -->|いいえ| F["末尾を外して親同士を同じ方法で比較"]
  F --> G{"親が一致？"}
  G -->|いいえ| H["親の順を採用"]
  G -->|はい| I["末尾の値を数値順または辞書順で比較"]
```

[name_order_key](../lib/levels.rb) は、この再帰を Ruby の配列比較で表します。
種類の配列は右から、値の配列は左から作ります。種類がそろったときだけ
値を比べるため、数値と文字列の大小を Ruby に問い合わせることはありません。

| 名前 | 種類を末尾から読む | 値を先頭から読む |
|---|---|---|
| `z.10.3` | 数値、数値、文字列 | `["z", 10, 3]` |
| `a.2` | 数値、文字列 | `["a", 2]` |
| `a.10` | 数値、文字列 | `["a", 10]` |
| `a.«2»` | 文字列、文字列 | `["a", "2"]` |

上の表は `Level.normalize` の順序です。最初の二行は末尾から二つ目の種類で決まり、
次の二行目と三行目は種類がすべて同じなので、数値の 2 と 10 で決まります。
表示だけでは区別できない名前には、次節の変換を加えてから Ruby に渡します。

## 182. 同じ表示の二つの公理を区別する

次の二つの名前を Lean の `toString` に渡すと、どちらも `«a.b»` と表示されます。

```lean
let a := Name.str .anonymous "a.b"
let b := Name.str .anonymous "«a.b»"
```

最初の名前では、点が名前の区切りに見えないように Lean が引用符を付けます。
二つ目の名前では、引用符も名前の一部です。Ruby の Hash に表示だけを渡すと
二つの公理に同じキーを使うことになり、二つ目の登録が重複として拒否されます。

```mermaid
flowchart LR
  A["文字列 a.b"] --> B["通常の引用"]
  C["文字列 «a.b»"] --> D["終端記号を保護してから引用"]
  B --> E["キー «a.b»"]
  D --> F["キー «~#«a.b%BB»"]
  E --> G["環境の一つ目の公理"]
  F --> H["環境の二つ目の公理"]
```

[exportName](../tools/Export.lean) は、名前を構成する文字列のうち `»` を含むものと
`~#` で始まるものを保護します。後者も対象にするのは、変換後と同じ文字列を
ユーザーが最初から使っていても区別できるようにするためです。
対象の文字列では `%` を `%25` に、次に `»` を `%BB` に変え、先頭に `~#` を付けます。
これはこの教材の JSON 形式で使う規則です。

宣言、依存先、項の中の参照には同じキーを使います。宇宙レベルの順序を決めるときは
[name_order_key](../lib/levels.rb) が成分の区切りを確定してから、置換を逆順に戻します。
これで元から含まれていた `%BB` もそのまま残ります。古い出力で既に同じキーに
なった名前を区別するには、元の Lean 環境から再出力してください。

## 183. マクロが付けた名前と帰納法の仮定

マクロが別々に作った変数が混ざらないように、Lean は名前にスコープ情報を付けます。
例えば `child._@.Demo._hyg.42` のうち、変数の元の名前は `child` です。
この変数がコンストラクタの再帰引数なら、再帰子には対応する帰納法の仮定が必要です。
その名前を作るときは、元の名前に `_ih` を加えてからスコープ情報を戻します。

```mermaid
flowchart TD
  A["tree._@.child._@.Demo._hyg.42"] --> B["末尾から _@ を探す"]
  B --> C["元の名前 tree._@.child"]
  B --> D["スコープ _@.Demo._hyg.42"]
  C --> E["末尾の文字列に _ih を付ける"]
  E --> F["tree._@.child_ih._@.Demo._hyg.42"]
  D --> F
```

図の最初の `_@` は元の名前の一部です。[hypothesis_name](../lib/recursor.rb) は
Ruby の `Array#rindex` を使い、右側の `_@` で名前を分けます。

もう一つの注意点は、元の名前が数字で終わる場合です。Lean の通常の表示では、
マクロスコープ付きの名前で文字列を囲む引用符が省略されます。
[exportName](../tools/Export.lean) では各成分を引用してから Ruby に渡すため、
次の二つを区別できます。

| 元の成分 | 出力した引数名 | 生成される仮定名 |
|---|---|---|
| 文字列の 7 | `«7»._@.Demo._hyg.42` | `«7_ih»._@.Demo._hyg.42` |
| 数値の 7 | `7._@.Demo._hyg.42` | `7._ih._@.Demo._hyg.42` |

文字列には接尾辞を連結できます。数値はそのまま残し、新しい文字列成分を一つ足します。
この違いは再帰子を表示したときや、生成された型の束縛名まで比較するときに見えます。

## 184. 無名の帰納型の再帰子はどこに登録されるか

Lean の名前を木として考えます。`Name.anonymous` は木の根で、まだ一つも成分を
持ちません。Ruby 版でこの根を表示するときの文字列が `[anonymous]` です。
この表示を名前の一部として連結すると、カーネルが調べるべき登録先が変わります。

```mermaid
flowchart TD
  R["無名の根"] --> A["rec"]
  R --> B["rec_1"]
  R --> T["Tree"]
  T --> C["Tree.rec"]
  R --> Q["文字列成分 «[anonymous]»"]
  Q --> D["«[anonymous]».rec"]
```

図の左の二つは、無名の型が `List` を介して再帰するときに生成される再帰子です。
例えば `node : List T → T` の `T` が無名の型なら、`rec` が木を、
`rec_1` が木のリストを処理します。右端の例では文字列が一成分あるため、
再帰子の名前にもその成分が残ります。

### 名前の違いが宣言の受理に影響する場合

無名の型を登録するとき、既に `rec` という公理があれば、型の登録前に失敗します。
一方、同じ宣言のコンストラクタを `rec` と名付けた場合、最初の検査ではまだ
その名前は空いています。型とコンストラクタの登録後、再帰子の登録で失敗します。
例外が保持する環境を調べると、後者にだけ無名の型が見つかります。
呼び出し元の環境はどちらの場合も変わりません。

[append_name](../lib/inductive.rb) は、予約名の検査、再帰子の登録、
[入れ子の補助再帰子](../lib/nested.rb) の生成に共通の名前を使うための関数です。
マクロスコープ付きの型 `Tree._@.Demo._hyg.42` に `rec` を足すと、
スコープが名前の末尾から外れるので、出力は `Tree.«_@».Demo._hyg.42.rec` になります。
同じ規則でコンストラクタ名の親を取り除くと、分岐名には `mk` だけが残ります。

## 185. リテラルを受け取った再帰子はどこまで計算するか

再帰子は、調べたい値（主引数）のコンストラクタに応じて分岐を選びます。
文字列リテラルの場合は、文字のリストを作り、`String.ofList` に渡して
コンストラクタを求めます。この変換をしても分岐が決まらない場合があります。

```mermaid
flowchart TD
  A["主引数を弱頭簡約"] --> B{"値の形は？"}
  B -->|自然数リテラル| C["Nat.zero または Nat.succ に変換"]
  B -->|文字列リテラル| D["String.ofList に文字のリストを渡して簡約"]
  B -->|それ以外| E["条件を満たす構造体なら η 展開を試す"]
  C --> F{"対応する計算規則がある？"}
  D --> F
  E --> F
  F -->|はい| G["分岐にフィールドを渡す"]
  F -->|いいえ| H["再帰子の適用をそのまま残す"]
```

### 本体のない関数で違いを観察する

[公式カーネルに渡す実験](../tools/Utf8.lean) では、空の環境に一つの自然数を持つ
構造体 `String` を登録します。`String.ofList : List Char → String` は公理として
型だけを与えます。再帰子の分岐は、フィールドの値を使わずに常に 7 を返します。

| 主引数 | 通る経路 | 結果 |
|---|---|---|
| 空文字列リテラル | リストに変換すると本体のない関数で止まる | 元の再帰子の適用 |
| `String.ofList []` | 構造体の η 展開でフィールドを射影として取り出す | 7 |
| `String.mk 0` | コンストラクタに対応する規則を使う | 7 |

最初の二行は、途中で同じ形の式が現れます。[reduce_recursor](../lib/recursor.rb)
が変換前に `literal` を記録するのは、リテラルの変換後にもう一度別の経路に
入るのを防ぐためです。簡約が止まった一行目も型検査には通っています。
標準の環境では `String.ofList` に本体があるので、空文字列でも 7 まで計算できます。

## 186. 加算の型だけでどこまで証明できるか

空の環境で `Nat.add : Nat → Nat → Nat` を公理として登録します。
さらに `x : Nat` と `P : Nat → Prop` を登録し、次の二つの宣言を順に渡します。

```lean
axiom h : P (Nat.add x 0)
theorem claim : P x := h
```

通常の Lean ファイルには既に加算の定義があります。この実験では
[mkEmptyEnvironment から始める比較試験](../tools/BareNat.lean) を使うので、
加算を定義する式は環境に入っていません。

```mermaid
flowchart TD
  A["証明 h の型 P (Nat.add x 0) と宣言の型 P x を比較"] --> B["Nat.add x 0 と x を比較"]
  B --> C{"両引数が数値になる？"}
  C -->|"はい。例として 6 と 2"| D["組み込み加算で 8 を得る"]
  C -->|"いいえ。x の値が不明"| E{"Nat.add の本体がある？"}
  E -->|ある| F["本体を展開して比較を続ける"]
  E -->|ない| G["Nat.add x 0 のまま残る"]
  G --> H["x と一致せず、型不一致で拒否"]
```

Ruby の [claim_rows](../tools/bare_nat_probe.rb) で `given` が証明の型、
`app(predicate, target)` が宣言の型です。定理の登録まで試すと、
加算の簡約で一段進みすぎた場合に、どの証明が通ってしまうかが分かります。

教材用の加算を試すには `MiniLean::Prelude.new` を使います。
`MiniLean::Checker.new(lean_nat: false)` だけでは加算の再帰規則は加わりません。
古い環境で受理された定理は、既定値を変更しても自動的には再検査されません。

## 187. 加算の再帰を式として読む

教材用 Prelude の [install_addition](../lib/prelude.rb) は次の関数を組み立て、
型が `Nat → Nat → Nat` であることを検査してから `Nat.add` として登録します。

```lean
fun (x y : Nat) => Nat.rec (motive := fun _ => Nat) x (fun _ sum => Nat.succ sum) y
```

最後の `y` が再帰の対象です。ゼロの分岐では最初の値 `x` を返します。
後者の分岐で渡される二つの引数のうち、直前の自然数は使いません。
直前までの合計 `sum` だけを受け取り、一つ増やします。

```mermaid
flowchart TD
  A["Nat.add x 2"] --> B{"どの入口で観察する？"}
  B -->|kernel_whnf| C["Nat.rec を含む定義を展開"]
  C --> D["Nat.succ (Nat.rec motive x step 1)"]
  B -->|教材の whnf| E["右引数を一つ減らす"]
  E --> F["Nat.succ (Nat.add x 1)"]
  D --> G["どちらも succ (succ x) と定義的に等しい"]
  F --> G
```

Ruby で `k.constant_info("Nat.add").value` を読むと、検査済みのラムダ式が見えます。
教材では非常に大きな数を足す例も扱うため、`whnf` は再帰呼び出しを短い形で残します。
この処理を使えるのは、教材の定義を登録した環境で両引数を与えたときです。

[`with_kernel_arithmetic`](../lib/nat_reduction.rb) は `kernel_whnf`、
`kernel_is_def_eq?`、`kernel_check`、`add_decl_core` の間、教材の省略処理を止めます。
この間は教材用の比較キャッシュも退避し、例外が発生しても `ensure` で元に戻します。

Lean 4.37.1 の標準ライブラリは加算に `Nat.brecOn` を使います。
その定義での停止位置を調べる場合は、[モジュール再検査](../tools/module_replay.rb) で
標準ライブラリの宣言を読み込んでください。

## 188. 引数を二つ書くと同じ関数になるか

[公式テスト etaFirst.lean](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/tests/elab/etaFirst.lean)
の `tst2` は、関数をいったん二つの引数に適用してから、その二つをラムダ式で
束縛し直す例です。この操作を関数の η 展開と呼びます。

```lean
theorem tst2 : (fun a b => Nat.add a b) = Nat.add :=
  Eq.refl (fun a b => Nat.add a b)
```

証明 `Eq.refl f` の型は `f = f` です。これを上の定理の証明に使えるか判断するために、
カーネルは `fun a b => Nat.add a b` と `Nat.add` を比較します。
教材の加算では次のように両側を同じ形にできます。

```mermaid
flowchart TD
  L["左辺のラムダ式"] --> A["本体は Nat.add a b"]
  A --> B{"b を 0 または succ の形にできる？"}
  B -->|できる| C["教材用の規則で一段計算"]
  B -->|"今回は変数なのでできない"| D["登録した加算の本体を開く"]
  R["右辺の定数 Nat.add"] --> E["定義を開いてラムダ式を得る"]
  D --> F["両辺の本体が Nat.rec motive a step b で一致"]
  E --> F
```

Ruby の [reduce_add](../lib/nat_reduction.rb) は、右引数がまだ分からないとき
`nil` を返します。[whnf_core](../lib/kernel_reduction.rb) はそれを受けて定義の展開に進みます。
ここで元の式を返すと、呼び出し元は簡約結果が得られたと判断し、左辺にだけ
`Nat.add` が残ります。第187節のように右引数が 2 なら、従来どおり短い式を返せます。

引数を入れ替えた `fun a b => Nat.add b a` では、再帰を進める引数も変わります。
加算の交換法則を証明できても、この二つの関数は定義的等価性だけでは一致しません。

### 512 引数の関数を比較するときの深さ

今度は本体のない関数 `f : Nat → Nat → Nat` を考えます。
`fun x y => f x y` と `f` を比較するには、右辺に足りない引数を一つずつ補います。

```mermaid
flowchart TD
  A["左は fun x y => f x y、右は f"] --> B["右を fun x => f x に展開"]
  B --> C["同じ x の下で fun y => f x y と f x を比較"]
  C --> D["右を fun y => f x y に展開"]
  D --> E["同じ y の下で f x y と f x y が一致"]
  E --> F["各比較の呼び出し元に戻る"]
```

引数を増やすと、次の比較が終わるまで待つ呼び出しも増えます。
[eta_equal?](../lib/reduction.rb) は [with_comparison_branch](../lib/comparison_cache.rb)
を通して、16 段ごとに新しい Ruby の `Fiber` で続きを実行します。
同じ検査器を使うため、深さと計算回数を記録する `Budget` は切り替え前と同じです。
Ruby のスタックを分けても、Lean の上限を超えれば検査は止まります。

[Lean 側](../tools/Regular.lean) と [Ruby 側](../tools/regular_probe.rb) では、
関数を引数に取る型 `etaOn` と、`etaOn f` の値を用意します。
その値を `etaOn (fun x y => f x y)` として登録できるかを調べます。
これなら関数の比較を宣言の型検査の中で実行でき、再帰上限も指定できます。

| 関数の引数の数 | 深さ超過になる上限 | 受理される上限 |
|---:|---:|---:|
| 4 | 測定範囲になし | 1 |
| 8 | 1 | 2 |
| 16 | 2 | 3 |
| 512 | 64 | 65 |

表の値は `addDeclCore` に渡す上限です。内部ではその 16 倍を深さの上限として使います。
この倍率と Ruby が `Fiber` を分ける間隔は別々に決まります。

### フィールドが空でも型の比較は続く

次の二つの構造体にはフィールドがありません。`n` と `t` は型のパラメータです。

```lean
structure Tag1 (n : Nat) where
structure Tag2 (t : Tag1 0) where

example (b₁ : Tag1 Nat.zero) (b₂ : Tag2 b₁) :
    b₂ = @Tag2.mk (@Tag1.mk 0) := rfl
```

```mermaid
flowchart TD
  A["b₂ と Tag2.mk (Tag1.mk 0)"] --> B["型を比較する"]
  B --> C["Tag2 b₁ と Tag2 (Tag1.mk 0)"]
  C --> D["引数 b₁ と Tag1.mk 0"]
  D --> E["型 Tag1 Nat.zero と Tag1 0"]
  E --> F["Nat.zero と 0 が一致"]
  F --> G["Tag1 の比較が成功し、Tag2 に戻る"]
```

各段で型の一致を確かめてからフィールドを調べます。図の最後の 0 を
1 に替えると、`Tag1 Nat.zero` と `Tag1 1` が異なるため比較は失敗します。
[比較試験](../tools/Regular.lean) では、各段の型を直前の値に依存させ、
1,024 段まで型と値を照合します。異なる型の値を比較する負例は 8 段で試します。

[record_eta?](../lib/reduction.rb) は型の比較に入る前から
`with_comparison_branch` で戻り先を保持します。フィールドの比較時にだけ
Ruby のスタックを切り替えると、この例では切り替える機会がありません。

### 構造体の η 展開で、内側から戻ってくる経路

`EtaBox α` は値を一つだけ持つ構造体です。`b : EtaBox (EtaBox Nat)` から
中身を二度取り出し、同じ順に包み直すと、元の箱と定義的に等しくなります。

```lean
structure EtaBox (α : Type) where
  value : α

example (b : EtaBox (EtaBox Nat)) :
    b = EtaBox.mk (EtaBox.mk b.value.value) := rfl
```

Ruby の [record_eta?](../lib/reduction.rb) は、構成子に渡した各引数を
もう一方の構造体から取り出した値と比較します。
次の図では、もう一つの例として各層が番号も持つ場合を考えます。

```mermaid
flowchart TD
  A["外側の Layer を比較"] --> B["第 1 フィールドの中身を比較"]
  B --> C["内側の Layer を同じ手順で比較"]
  C --> D{"内側の全フィールドが一致したか"}
  D -->|はい| E["外側に戻り第 2 フィールドの番号を比較"]
  D -->|いいえ| F["この η 展開では一致しない"]
  E -->|番号が等しい| G["外側も一致"]
  E -->|番号が違う| F
```

[回帰テスト](../test/checker_test.rb) はこの構造を 512 段重ねます。
最外層の番号だけを 0 に置き換えると、元の番号が未知なので一致を確認できません。
途中で Ruby の `Fiber` を切り替えても、外側の番号の比較が残っていることを確かめられます。

`ruby tools/regular_probe.rb` は、1 フィールドの箱を使って公式カーネルと比較します。
`BOXETA` は左右を交換した場合と、最深部の値を 0 に変えた場合の判定です。
`BOXDEPTH` は組み直した箱を型の引数に使う宣言の検査結果です。

| 箱の段数 | 深さ超過になる上限 | 受理される上限 |
|---:|---:|---:|
| 8 | 1 | 2 |
| 16 | 2 | 3 |
| 512 | 64 | 65 |
| 1,024 | 128 | 129 |

この境界は上の宣言を使った測定値です。フィールド数や型が変われば、
同じ段数でも型検査に必要な深さは変わり得ます。

### 関数適用とラムダ式が交互に現れるとき

`observeLambda : (Nat → Nat) → Nat` は、本体のない定数とします。
次の式の一番内側で `x` を参照すると、束縛変数の番号は 2 になります。
手前に `_z` と `_y` の二つの束縛があるためです。

```lean
axiom observeLambda : (Nat → Nat) → Nat

example :
    (fun x : Nat => observeLambda (fun _y => observeLambda (fun _z => x))) =
    (fun x : Nat => observeLambda (fun _y => observeLambda (fun _z => (fun a => a) x))) :=
  rfl
```

```mermaid
flowchart TD
  A["外側の λ で x を導入"] --> B["observeLambda の引数を比較"]
  B --> C["λ で _y を導入"]
  C --> D["observeLambda の引数を比較"]
  D --> E["λ で _z を導入"]
  E --> F["左は #2、右は恒等関数を #2 に適用"]
  F --> G["右を β 簡約すると両方とも x"]
```

右辺の最後の `x` を `_z` にすると、右は変数番号 0 になり、比較は失敗します。
[compare_binders](../lib/reduction.rb) は、ラムダ式の本体が関数適用のときに
一般の比較処理へ戻ります。ここで [with_comparison_branch](../lib/comparison_cache.rb)
を通ることで、交互に現れる式でも Ruby の呼び出しが一つのスタックに集中しません。

同じ `x` を外側の文脈で探すには、使っていない束縛を二つ越え、番号を 2 から 0 に戻します。
`@shifted_ids` は式の番号と移動量を組にして、付け替え後の式の番号を保存します。
比較結果を探すときは移動先の文脈も使います。別のラムダ式で導入された変数も
番号 0 になり得るので、式の番号だけで比較結果を共有すると別の変数を取り違えます。

`ruby tools/regular_probe.rb` の `ALTSCOPE` 行は外側と内側の変数を区別する試験です。
`ALTAPP` 行は最深部の値を比較し、`ALTDEPTH` 行はその式を型の引数に使った宣言を
再帰上限の前後で検査します。1,024 段の例では上限 128 で深さ超過、129 で受理となります。

## 空の環境で射影を検査する

Ruby の `proj("Nat", 0, nat(0))` は「自然数 0 から第 0 フィールドを取り出す」という項です。
空の環境でも、カーネルは数値リテラルの型を `Nat` と推論できます。
一方、コンストラクタの個数や引数の型を知るには、環境から宣言を読み出す必要があります。
この二つの処理を [projected_field_type](../lib/recursor.rb) で追ってみましょう。

```mermaid
flowchart TD
  A["対象の型を推論して弱頭正規形にする"] --> B{"添字が 0 以上 2^63 未満か"}
  B -->|いいえ| E["invalidProj"]
  B -->|はい| C{"型の先頭は指定した名前の定数か"}
  C -->|いいえ| E
  C -->|はい| D{"環境にその宣言があるか"}
  D -->|いいえ| F["unknownConstant"]
  D -->|はい| G{"単一コンストラクタの帰納型で引数の数が正しいか"}
  G -->|いいえ| E
  G -->|はい| H["型パラメータを代入する"]
  H --> I{"次の束縛子 Π があるか"}
  I -->|いいえ| E
  I -->|はい| J{"Prop の射影制限を満たすか"}
  J -->|いいえ| E
  J -->|はい| K{"目的の位置か"}
  K -->|はい| L["束縛子の引数型を返す"]
  K -->|いいえ| M["残りの型に今のフィールドの射影を代入する"]
  M --> I
```

同じ項でも、空の環境では `unknownConstant Nat`、`Nat : Type` を公理として登録すると
`invalidProj` になります。公理にはフィールドの宣言がないためです。
空の環境のまま指定名を `String` に変えると、推論した型名と一致しないので、宣言を探す前に止まります。
64 ビット版では添字にも境界があります。最上位の 1 ビット分を除いた範囲の最大値
`2**63 - 1` なら宣言を検索し、次の値では添字の検査で止まります。

リポジトリのルートで `ruby tools/bare_nat_probe.rb` を実行すると、
[Lean の入力](../tools/BareNat.lean) と [Ruby の入力](../tools/bare_nat_probe.rb) で
数値と文字列の射影を含む 49 件を照合できます。

### フィールドを順に読む理由

[比較用の帰納型](../tools/Diagnostics.lean) の `ProbeDependent : Prop` は、
自然数 `n` と等式の証明 `h` を受け取るコンストラクタを持ちます。
引数の並びを Lean の記法で書くと `(n : Nat) → (h : n = n) → ProbeDependent` です。

証明 `p : ProbeDependent` から第 1 フィールドを取り出すと仮定します。
型 `n = n` を具体化するには、第 0 フィールドから得た自然数で `n` を置き換える必要があります。
ところが `Prop` の証明からこの自然数を射影することはできません。
第 2 フィールドを指定しても、範囲外と分かる前に同じ制約に触れます。
一方、後続の型が `0 = 0` なら自然数を参照せずに済むので、第 1 フィールドを取り出せます。

`ruby tools/diagnostic_probe.rb` は公式版とエラーの種類を比較します。
どちらの経路でも公式版は `invalidProj` を返すため、Ruby 内でどこまで進んだかは
[単体テスト](../test/diagnostic_test.rb) で別に確認します。

### 同じ位置の射影を比較するとき

`unknownText : String` を本体のない公理、`knownText` を `"abc"` の別名とします。
両方の第 0 フィールドはバイト列です。これらを比較するとき、
[matching_projections?](../lib/delta.rb) はまず文字列同士の比較で解決できるか試します。

```mermaid
flowchart TD
  A["unknownText.0 と knownText.0"] --> B["別名を開くと右の対象は文字列リテラル"]
  B --> C{"左からフィールドを取り出せるか"}
  C -->|いいえ| D["右の取り出しを保留して対象同士を比較"]
  C -->|はい| E{"右からも取り出せるか"}
  E -->|はい| F["フィールド同士を比較"]
  E -->|いいえ| D
  D -->|一致| G["射影も一致"]
  D -->|一致を確認できない| H["射影自体の簡約を試す"]
```

この例では左の本体が分からないため、右の文字列を開いてもフィールド同士を比較できません。
射影自体を簡約する段階まで待つと、文字のリストを作る処理が 1 回で済みます。
結果の `false` はカーネルが定義的等価性を確認できなかったという意味です。
二つのバイト列が異なるという命題の証明にはなりません。

[Ruby テスト](../test/delta_test.rb) は文字列の展開回数を記録します。
`ruby tools/utf8_probe.rb` では [Lean 側](../tools/Utf8.lean) と比較結果を照合します。

### 射影の対象が注釈で包まれているとき

`ProbeTypes` には型を格納するフィールドが二つあります。
たとえば `⟨Nat, Nat → Nat⟩` と `⟨Nat, Nat⟩` は第 2 フィールドが異なりますが、
第 1 フィールドを取り出せばどちらも `Nat` です。

```mermaid
flowchart TD
  A["注釈付きの x と y から第 1 フィールドを射影"] --> B{"対象の定義を直接展開できるか"}
  B -->|はい| C["展開後に簡易比較"]
  B -->|注釈が外側にある| D["対象同士の比較に一段入る"]
  C -->|未確定| D
  D --> E["注釈の中身を比較"]
  E -->|一致| F["射影も一致"]
  E -->|不一致| G["両辺の射影を簡約し、第 1 フィールドを比較"]
```

注釈は型の意味を変えませんが、比較を始める位置は計算予算に影響します。

注釈付きの式を `["mdata", data, body]` と表します。同じ配列を
`data` と `body` の両方に渡しても、名前を無視してよい場所は異なります。

```mermaid
flowchart TD
  M["mdata"] --> D["data  注釈"]
  M --> B["body  式"]
  D --> V["Metadata で包み、値をそのまま比較"]
  B --> A["λ の表示名を除いて構造を比較"]
  V --> S["両方一致すれば構造が一致"]
  A --> S
  S -->|注釈だけ違う| K["定義的等価性の判定では本体を比較"]
```

例えば `Nat` に付けた `borrowed` が片方だけ真なら、構造は異なります。
本体はどちらも `Nat` なので定義的には等しくなります。
`ruby tools/upstream.rb` の `METAEQ false true` はこの順に
Lean の式の比較と `Kernel.isDefEq` を Ruby の結果と照合した記録です。
配列が偶然 λ 式の形をしている場合は `test/context_test.rb` で試せます。

[unfold_pair](../lib/delta.rb) は射影の対象に対して、最初に定義の展開を試します。
その前に注釈を外すと、対象同士の比較に入る 1 回を数え落とします。

次の値は [Lean 側の宣言](../tools/Limits.lean) と [Ruby 側の宣言](../tools/limit_probe.rb)
を検査して、時間切れにならずに結果が出る最小の heartbeat 上限を測ったものです。
各行の上限を 1 減らしたときに時間切れになることも検査します。

| 例 | 比較する対象 | 検査結果 | Lean 4.37.1 と Ruby の上限 |
|---|---|---|---:|
| taggedAlias | 定義とその別名 | 受理 | 34 |
| taggedOther | 別々の公理 | 型不一致 | 40 |
| taggedMixed | 別名の展開で一致する 2 組 | 受理 | 49 |
| taggedDifferentTail | 第 2 フィールドだけが異なる | 受理 | 119 |
| taggedDifferentHead | 第 1 フィールドだけが異なる | 型不一致 | 104 |

## 宇宙レベルを代入するとき、どの枝を作り直すか

`RawLevel.{u, v} : Sort (imax (max u 0) v)` を考えます。
`max u 0` と `u` は定義的に等価です。しかし、推論結果を Ruby の配列として読むと、
`[:max, :u, 0]` と `:u` は異なります。そこで、比較時の正規化と代入時の処理を分けます。

```mermaid
flowchart TD
  A["max u 0 の u を置換する"] --> B{"同じ変数をそのまま使うか"}
  B -->|はい| C["両方の子が変わらない"]
  C --> D["元の max u 0 を返す"]
  B -->|いいえ| E["新しい変数 w を左の子にする"]
  E --> F["make_max で max w 0 を組み直す"]
  F --> G["結果は w"]
```

例えば `v` だけを `w` に替えると、左の枝は変わらず `imax (max u 0) w` になります。
[replace_level](../lib/levels.rb) の `changed` は、作り直す必要のある節だけを記録します。
Ruby では `assert_same` を使うと、左の配列をそのまま再利用したことまで確認できます。

### 同じ名前でも別の変数になる場合

公式カーネルの [update_max](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/level.cpp#L268-L275)
は、置換前後の子が同じオブジェクトかを調べます。別に作った同名の `u` を渡すと、
左の枝を組み直すので結果は `imax u v` です。

Ruby の `Symbol` だけでは、同じ名前の変数を別々に作ったかどうかを記録できません。
そこで、単独の `kernel_check` では同名のシンボルを再利用し、別の宣言が
`with_levels` で束縛した同名の変数には、置換表の中だけで `FreshParameter` の印を付けます。
共有関係を明示したいときは `Levels::Parameter` を使います。
次の例はリポジトリのルートで `ruby -r./lib/checker` に渡せます。

```ruby
include MiniLean::Terms
u = MiniLean::Levels::Parameter.new(:u)
other = MiniLean::Levels::Parameter.new(:u)
p u == other     # true  同じ名前
p u.equal?(other) # false 別のオブジェクト

left = sort([:max, u, 0])
right = sort([:max, other, 0])
env = MiniLean::Checker.new.add_decl_core(
  :axiom, name: "TwoNodes", levels: [:u], type: pi(left, right)
)
p env.kernel_check(const("TwoNodes", u)) == pi(left, sort(u))         # true
p env.kernel_check(const("TwoNodes", other)) == pi(sort(other), right) # true
```

宣言が束縛する名前は `:u` 一つです。型の左と右にある二つの出現を区別するために、
同じ名前を持つオブジェクトを二つ作りました。

```mermaid
flowchart TD
  P["TwoNodes に左の u を渡す"] --> L["引数型の max u 0"]
  P --> R["結果型の max u 0"]
  L --> S["同一のオブジェクトなので元の枝を使う"]
  R --> D["別のオブジェクトなので組み直す"]
  S --> A["Sort (max u 0)"]
  D --> B["Sort u"]
```

右の `other` を渡すと、組み直す側も逆になります。型の等価性だけを見ると、この違いを見落とします。

### max と imax で同名の二つの節をまとめる

同じ名前の宇宙変数を ① と ② で区別します。まず `max a b` に ① と ② を
代入すると、二つの引数は構造が等しいため、一つにまとまります。
ここで残るのは左側の節です。この違いは次の代入で観察できます。

```mermaid
flowchart TD
  A["max ① ②"] --> L["① が残る"]
  B["max ② ①"] --> R["② が残る"]
  L --> S["max ① 0 の ① に同じ節を代入"]
  R --> T["max ① 0 の ① に別の節を代入"]
  S --> U["元の max ① 0 が残る"]
  T --> V["組み直すと ② になる"]
```

```ruby
require_relative "lib/levels"
levels = MiniLean::Levels
first = levels::Parameter.new(:u)
second = levels::Parameter.new(:u)
raw = [:max, first, 0]
chosen = levels.replace_level([:max, :a, :b], a: first, b: second)
result = levels.replace_level(raw, u: chosen)
p result.equal?(raw)       # true
p levels.equal?(result, second)  # true
```

`a:` と `b:` に渡す変数を交換してみてください。最初の出力は false に変わり、
二つ目は true のままです。[公式比較試験](../tools/Levels.lean) では
`Merge` と `Wrap` の二つの宣言を使い、`Kernel.check` が返す型を調べます。
`imax` に同名のパラメータを渡した場合も含めて、引数の組を各 4 通り試します。

### 型を再利用するときは宇宙変数の名前を見る

前節では、宇宙代入でどの節を作り直すかを調べました。代入を実行する前に、
型をすでに求めていればその結果を使えます。このときに照合するのは式の構造です。
同じ名前の宇宙変数なら、別のオブジェクトでも同じ構造として扱います。

```ruby
require_relative "lib/checker"
include MiniLean::Terms
k = MiniLean::Checker.new
other = MiniLean::Levels::Parameter.new(:u)
raw = sort([:max, :u, 0])
k.polymorphic("Wrap", [:u], raw)
a = const("Wrap", :u)
b = const("Wrap", other)
p k.kernel_check(lam(a, b))[2] == raw          # true
p k.kernel_check(lam(b, a))[2] == sort(other)  # true
p k.kernel_check(b) == sort(other)             # true
```

ここで `[2]` は、ラムダの型として得た Π の結果型を取り出します。

```mermaid
flowchart TD
  A["fun x : a => b の型を調べる"] --> B["先に a の型を推論"]
  B --> C["Wrap.{u} の型として Sort (max u 0) を保存"]
  C --> D["本体 b の型を照会"]
  D --> E{"定数名と宇宙引数の構造が一致するか"}
  E -->|はい| F["保存していた型を返す"]
  E -->|いいえ| G["新しい宇宙引数を代入する"]
```

[TermIndex](../lib/term_index.rb) は索引を作るときだけ名前を取り出します。
そのため、単独で `b` を調べるときには `other` が元の節と異なることが分かります。
また `u` と `max u 0` は定義的に等しくても、構造が違うので別々に記録します。
[比較試験](../tools/Levels.lean) の `LEVELCACHE` は、型に現れない第二の宇宙引数も
変えて、どの場合に記録を再利用するかを調べます。

### モジュールを読み戻しても二つの u を区別する

[TermTable.lean](../tools/TermTable.lean) は宣言ごとに宇宙変数へ連番を付けます。
例えば、型の左と右に別々の `u` があり、本体が左の `u` を参照すると、次の表ができます。

```mermaid
flowchart LR
  A["型の左にある u"] --> P["param, u, 0"]
  B["型の右にある u"] --> Q["param, u, 1"]
  C["本体の u"] --> P
  P --> U["Ruby の Parameter ①"]
  Q --> V["Ruby の Parameter ②"]
```

変数を区別するには、親の式を記録する順序も重要です。二つの `Sort (max u 0)` を
名前だけで同じ式と判定してしまうと、右の変数を調べる機会がなくなります。
そこで宇宙変数を含む式は、同じオブジェクトを再訪したときに限って前の行を使います。
宇宙変数を含まない式は、従来どおり構文で共有します。

出力ツールの `unsafe` は Lean のメモリ上の同一性を調べるために使います。
アドレスは検索表の中だけで使い、ファイルには連番を保存します。
[Signature](../tools/signature.rb) は同じ番号に二つの名前が付いていたら読み込みを拒否します。
古い形式の `["param", "u"]` も読み込めますが、番号がないので元の共有関係は分かりません。
連番の有効範囲は一つの宣言の型・本体・計算規則です。

`ruby tools/level_probe.rb` は [Lean の例](../tools/Levels.lean) と
[Ruby の推論結果](../tools/level_probe.rb) の構文を照合した後、宇宙レベルの等価性と
帰納型のフィールドとして受理されるかを組ごとに比較します。

## モジュールを調べるときの名前の読み方

Lean の名前は文字列と数値の成分を連ねたものです。例えば `f.1` の末尾は数値の
`1` で、`f.«1»` の末尾は文字列の `"1"` です。引用符内の点は区切りになりません。

この違いは `module_index_for` で宣言の出所を調べるときにも現れます。
環境には通常の宣言と、コード生成に使う補助名の二つの表があります。
両方に同じ名前があるとき、末尾の成分がどちらを先に調べるかを決めます。

```mermaid
flowchart TD
  A["f.«_closed_a.b»"] --> B["末尾は _closed_a.b"]
  C["f.«x._closed_0»"] --> D["末尾は x._closed_0"]
  B --> E["補助名の表を先に調べる"]
  D --> F["通常の宣言の表を先に調べる"]
  E -->|見つからない| G["通常の宣言の表を調べる"]
  F -->|見つからない| H["補助名の表を調べる"]
```

両方の例に `_closed_` が含まれますが、末尾の成分がこれで始まるのは上の例だけです。
補助名の表で見つかっても、型検査で使える定数が増えるわけではありません。

[名前の分解](../lib/names.rb) と [出所の照会](../lib/environment.rb) を追ってから
`ruby tools/codegen_name_probe.rb` を実行してみてください。
[Lean 側](../tools/CodegenNames.lean) は公式の `looksLikeCodegenName` を呼びます。
Ruby 側は二つの表に異なるモジュール番号を登録し、実際にどちらが返るかを21例で照合します。

## 環境拡張の状態と世代番号

環境に宣言以外の情報も持たせたいとき、Lean は環境拡張を使います。
例えば、ある拡張に依存した計算結果を再利用するとき、拡張が更新されたかどうかを
世代番号で調べられます。ここでは二つの整数を状態にして、更新の順序を追います。

```ruby
require_relative "lib/checker"

a = MiniLean::EnvExtension.new(0, track_gen: true)
b = MiniLean::EnvExtension.new(10, mode: :local, track_gen: true)
base = MiniLean::Checker.new(extensions: [a, b])
first = a.modify_state(base) { |n| n + 1 }
left = a.set_state(first, 1)
right = b.set_state(first, 20)

[base, first, left, right].each do |env|
  p [a.get_state(env), b.get_state(env), a.get_gen(env), b.get_gen(env), env.tracked_gen]
end
```

各行の先頭二つが値、次の二つが拡張ごとの世代番号、最後が全体の世代番号です。

```mermaid
flowchart TD
  A["base　値 0, 10　世代 0, 0　全体 0"] -->|a に 1 を足す| B["first　値 1, 10　世代 1, 0　全体 1"]
  B -->|a に同じ値を書き戻す| C["left　値 1, 10　世代 2, 0　全体 2"]
  B -->|b に 20 を書く| D["right　値 1, 20　世代 1, 1　全体 2"]
```

`left` では値が同じでも書き込みがあったため、世代が進みます。
`first` から別の枝を作った `right` では、全体の世代番号が同じ 2 でも値が異なります。
そのため、枝の外に保存した計算結果を世代番号だけで別の枝に流用すると誤る場合があります。
`modify_state(env, bump_gen: false)` を使うと、その書き込みは世代に反映されません。

### 検査済みの環境には何が残るか

Ruby 版は [EnvExtension](../lib/extensions.rb) の登録先を `Checker.new` で指定します。
更新すると、既存の環境を残したまま新しい環境が返ります。
配列、ハッシュ、文字列は保存時に複製して凍結するため、元の配列を編集しても以前の状態を保てます。

| モード | 現在の枝に更新を反映 | `to_kernel_env` に更新を反映 | 世代の追跡 |
|---|---|---|---|
| `:main_only`（既定） | する | しない | 任意 |
| `:local` | する | しない | 任意 |
| `:sync` | する | する | 不可 |

この表は同期的に宣言を追加する場合の動作です。
[永続拡張の保存と復元](persistent_extensions.md) も参照してください。カーネルの宣言は
[公式形式で保存して再検査](olean.md)できます。

`ruby tools/extension_probe.rb` は [Lean の初期化モジュール](../tools/ExtensionSetup.lean) を
一時ディレクトリでコンパイルし、[公式版の同期11地点と非同期3地点](../tools/Extensions.lean) と
[Ruby の状態](../tools/extension_probe.rb) を照合します。
宣言を追加した後も、現在の枝と検査済み環境の二つを区別して観察します。

### 別のスレッドで宣言を検査する

`add_decl_async` は宣言の入力と環境を分岐時に複製し、Ruby の `Thread` を返します。
ブロックは作業側の環境を受け取り、拡張を変更した環境を返します。
その枝で宣言の検査に成功すると、`job.value` から新しい環境を取得できます。
失敗した場合は `job.value` が例外を送出し、元の環境には宣言も状態の変更も残りません。

```ruby
require_relative "lib/checker"

shared = MiniLean::EnvExtension.new(5, mode: :sync)
notes = MiniLean::EnvExtension.new(0, mode: :async_worker)
base = MiniLean::Checker.new(extensions: [shared, notes])
job = base.add_decl_async(:axiom, name: "Job", type: base.sort(1)) do |worker|
  worker = shared.modify_state(worker) { |n| n + 7 }
  notes.set_state(worker, 23, async_decl: "Job")
end
joined = job.value
updated = shared.modify_state(joined) { |n| n * 2 }
p shared.get_state(updated)                    # 24
p shared.get_state(updated, mode: :local)      # 10
p notes.get_state(updated, async_decl: "Job")  # 23
```

```mermaid
flowchart LR
  A["初期値 5"] --> B["メイン側の値 5"]
  A --> C["作業側で 7 を足す"]
  C --> D["検査済みの値 12"]
  B -->|2 倍| E["local で読むと 10"]
  D -->|2 倍| F["sync で読むと 24"]
```

メイン側と検査済みの値が異なると、`modify_state` は両方に同じ関数を適用します。
ブロックを2回呼ぶ場合があるため、ファイルへの書き込みなど副作用を含めずに書きます。

| モード | 非同期検査での振る舞い |
|---|---|
| `:main_only` | 作業側からの更新を拒否する |
| `:local` | 作業側の世代番号と値はメイン側に持ち込まない |
| `:sync` | 合流後に読むと検査済みの値が得られる |
| `:async_main` | 宣言名を指定し、メイン側の状態を読む |
| `:async_worker` | 宣言名を指定し、その宣言を検査した枝の状態を読む |

公式版の `addConstAsync` は型の公開、定数の公開、検査完了を別の段階で扱います。
Ruby 版では、その途中を観察するために `begin_async_declaration` を使います。

### 型が読めても、まだ検査は終わっていない

`Example : Sort 2 := Sort 1` を例にします。作業スレッドが本体を検査し始める前に、
別のスレッドが型を読めることを、Ruby の `Queue` を使って確認します。
待ち時間を秒数で指定すると実行環境で結果が変わるため、ここでは合図を送って先に進めます。

```ruby
require_relative "lib/checker"

base = MiniLean::Checker.new
job = base.begin_async_declaration(:definition, name: "Example")
gate = Queue.new
thread = job.start(type: base.sort(2), value: base.sort(1)) do |worker|
  gate.pop
  worker
end

pending = job.find_async("Example")
p pending.signature.type              # ["sort", 2]
p pending.ready?(:constant)           # false
p base.contains_constant?("Example")  # false
gate << true
p pending.constant_info.value         # ["sort", 1]
checked = thread.value
p checked.kernel_check(base.const("Example")) # ["sort", 2]
```

```mermaid
sequenceDiagram
  participant R as 読み手
  participant J as 宣言の公開窓口
  participant W as 作業スレッド
  W->>J: commit_signature で型を公開
  R->>J: signature を読む
  J-->>R: Sort 2
  R->>W: gate に合図を送る
  W->>W: 本体を検査する
  alt 検査に成功
    W->>J: commit_const で本体を公開
    W->>J: commit_check_env で環境を公開
    J-->>R: 本体と検査済み環境
  else 検査に失敗
    W->>J: fail_pending で待機中の読み手を起こす
    J-->>R: 未公開の結果を求めた読み手に例外を返す
  end
```

[AsyncDeclaration](../lib/async_declaration.rb) では、型・本体・環境のどれを待つかを
指定して同じ条件変数を使います。通知を受けるたびに、必要な結果が公開済みかどうかを調べます。
本体の公開時には宣言名、種類、宇宙パラメータ、型が先の通知と一致するかを確認します。
公開された型だけでは証明や定義を利用できません。元の `base` は完了後も変化しません。

手動で各段階を進める場合は [比較例](../tools/extension_probe.rb) の
`declaration_rows` を参照してください。途中で処理を中止するときは `fail_pending` に例外を渡します。
自動実行する `start` は例外の通知も行います。

### 二つの宣言を一つの環境から探す

公理 `A : Sort 1` と定義 `B : Sort 1 := A` を順に登録します。
`B` の型を知らせるだけなら、`A` の検査結果を待つ必要はありません。
一方、`B` の本体を検査するときには、`A` がどんな型を持つかを検査済みの環境で調べます。

```ruby
require_relative "lib/checker"

base = MiniLean::Checker.new
gate = Queue.new
first = base.async_environment.add_decl_async(:axiom, name: "A", type: base.sort(1)) do |worker|
  gate.pop
  worker
end
second = first.add_decl_async(:definition, name: "B", type: base.sort(1), value: base.const("A"))
p first.contains_constant?("B")                # false
p second.find_async("B").signature.type        # ["sort", 1]
p second.find_async("A").ready?(:checked)      # false
gate << true
p second.to_kernel_env.kernel_whnf(base.const("B")) # ["const", "A", []]
```

```mermaid
sequenceDiagram
  participant R as 読み手
  participant A as 公理 A
  participant B as 定義 B
  R->>A: 登録して合図を待たせる
  R->>B: A の後に登録
  B-->>R: 型 Sort 1 を公開
  R->>A: 検査を進める
  A-->>B: A を含む検査済み環境
  B->>B: 本体 A の型を検査
  B-->>R: A と B を含む検査済み環境
```

[AsyncEnvironment](../lib/async_environment.rb) は宣言を追加するたびに新しい検索表を返します。
以前の表には後から追加した名前が現れません。名前がない場合は `find_async` が
すぐに `nil` を返します。名前があれば、型を待つ `signature` と、本体を含む情報を待つ
`constant_info` を選べます。合図を送る前に `second.to_kernel_env` を呼ぶと、
読み手自身が送るはずの合図を待ち続けてしまいます。

Ruby 版では型の通知を並行して行い、本体を登録順に検査します。途中で失敗すると、
その結果を必要とする枝は例外を受け取ります。失敗した宣言を含まない枝は引き続き利用できます。

### 公開側で名前を隠すと、検査済みの宣言はどうなるか

同じ宣言を三つの場所から調べます。非公開の `Hidden` を使って定理を証明した場合、
カーネルがその証明を検査するには `Hidden` の型が必要です。そこで公開用の検索表だけから
名前を省きます。公開側から同じ名前を再登録しようとしても、内部の表にあるため失敗します。

```mermaid
flowchart LR
  H["Hidden を非公開で登録"] --> I["内部の検索表<br/>Hidden と Fact"]
  F["Fact の型を通知"] --> I
  F --> P["公開用の検索表<br/>Fact の型のみ"]
  I --> C["証明を検査"]
  C --> K["検査済み環境<br/>Hidden と Fact の証明を保持"]
```

```ruby
require_relative "lib/checker"
base = MiniLean::Checker.new
env = base.async_environment(module_mode: true)
inside = env.add_decl_async(:axiom, name: "Hidden", type: base.sort(1), exported_kind: nil)
outside = inside.set_exporting(true)
p inside.contains_constant?("Hidden")                # true
p outside.contains_constant?("Hidden")               # false
p outside.to_kernel_env.contains_constant?("Hidden") # true
```

`Fact` を定理として登録するときに `exported_kind: :axiom` を指定すると、
公開側は型の通知だけで公理を読めます。内部で証明が失敗すれば `to_kernel_env` も失敗します。
定義を公理として公開する場合は、安全性の区分を知るために本体の情報を待ちます。
[比較用の Lean コード](../tools/Visibility.lean) では証明を登録する前に公開側を読み、
登録後に三つの場所を比較します。

### インポートした宣言の公開範囲

`ruby tools/module_replay.rb Init.Prelude --steps=2000000` を実行すると、
最後の `VISIBILITY` 行に公開方法ごとの件数が出ます。たとえば `Lean.withRef` は
内部では定義ですが、公開側からは型だけを持つ公理として見えます。
この公理を最初から検査環境に追加してしまうと、定義の本体を検査する機会が失われます。

```mermaid
flowchart TD
  A["Lean の内部環境"] --> B["型と本体を出力"]
  C["対象だけを public import"] --> D["公開表から名前と宣言の種類を照会"]
  B --> E["Ruby で依存先から順に検査"]
  D --> F["名前ごとの公開方法"]
  E --> G["検査済みの環境"]
  G --> H["内部からの検索"]
  G --> I["公開側からの検索"]
  F --> I
  I --> J["宣言全体・公理・該当なし"]
```

| Lean 4.37.1 の Init.Prelude | 件数 | 公開側の `find_constant` |
|---|---:|---|
| full | 1,966 | 内部と同じ宣言 |
| axiom | 254 | 安全な公理。本体は nil |
| unsafe_axiom | 16 | unsafe な公理。本体は nil |
| hidden | 115 | nil |

公理の欄には元から公理だった宣言も含みます。検査時に仮定した公理は 11 件です。
[出力処理](../tools/Module.lean) は対象モジュールを単独で公開インポートし、
補助コードが使う `Lean.CoreM` の公開範囲が混ざるのを防ぎます。
[再検査処理](../tools/module_replay.rb) は登録後に公開情報を結び付け、
`async_environment(module_mode: true).set_exporting(true)` から各名前を再照会します。
公開情報を持たない以前の出力では、すべての宣言が両側で見えます。

### 複数の import が同じモジュールに届くとき

次の例では、利用側で `Init.Core` を内部用に読み込み、`Init.Notation` を再公開します。
配列の 2 番目は公開するか、3 番目は `import all` で読み込むかを表します。

```ruby
require_relative "tools/module_replay"
imports = [["Init.Core", false, true], ["Init.Notation", true, false]]
rows, = ModuleReplay.export("Init.Core", imports: imports)
p rows.access.fetch("Init.Core").all          # true
p rows.access.fetch("Init.Core").exported     # false
p rows.access.fetch("Init.Prelude").exported  # true
```

次の図は同じ依存先へ向かう経路を簡略化したものです。

```mermaid
flowchart LR
  U["利用側"] -->|import all| C["Init.Core"]
  U -->|public import| N["Init.Notation"]
  C -.->|内部で利用| P["共通の依存先 Init.Prelude"]
  N -->|公開経路| P
```

[ImportGraph](../lib/import_graph.rb) は、読み込み元と依存先の間をつなぐ辺を順に調べます。
公開の辺だけで到達できる経路が一つでもあれば、依存先の公開宣言を外から参照できます。
`import all` は非公開の依存先も内部で参照できるようにします。さらにその先へ
`all` を伝えるには、次の辺にも `all` が必要です。

あるモジュールに二度到達したら、先に得た権限と新しい経路の権限を合わせます。
権限が広がったときだけ、その先の依存先をもう一度調べます。
これで先に内部用の経路をたどっても、後から届いた公開情報が末端まで伝わります。

`ruby tools/import_graph_probe.rb` は二つの import の順序を入れ替えて実行します。
Lean から各モジュールの依存関係と個別の公開表を取得し、Ruby が合成した結果を
公式版の `EnvironmentHeader.modules` と公開側の名前検索に照らして検査します。
この計算の対象は宣言です。メタプログラム用の実行コードのロードは含みません。

### import が定義的等価性を変える例

`Lean.firstFrontendMacroScope` は `Init.Prelude` 内で値が 1 になる定義です。
通常の import では型だけが届きます。この名前が自然数だと分かっても、
利用側のカーネルには数値 1 まで展開するための本体がありません。

```mermaid
flowchart TD
  R["再検査用 checker<br/>すべての本体を検査"] --> D["環境を複製"]
  D -->|import| A["利用側では公理<br/>型は Nat"]
  D -->|import all| B["利用側では定義<br/>本体を展開できる"]
  A --> C["1 と定義上等しいか → false"]
  B --> E["1 と定義上等しいか → true"]
```

リポジトリのルートで次の例を実行できます。読み込みを 2 回行うので時間がかかります。

```ruby
require_relative "tools/module_replay"
include MiniLean::Terms

name = "Lean.firstFrontendMacroScope"
[false, true].each do |all|
  imports = [["Init.Prelude", true, all]]
  rows, = ModuleReplay.export("Init.Prelude", imports: imports)
  replay = ModuleReplay.from_export(rows).checked_branch(roots: [name])
  kernel = replay.imported_environment
  p [kernel.find_constant(name).kind, kernel.kernel_is_def_eq?(const(name), nat(1))]
end
# [:axiom, false]
# [:definition, true]
```

`replay.checker` には検査した本体を残します。`replay.imported_environment` は
別の環境を作り、利用側に届かない名前を取り除きます。型だけが届く場合は、
本体と一緒に、定義を展開する優先度や簡約規則も取り除きます。
この処理には内部用の情報を含む新しい出力が必要です。
[公式版の比較コード](../tools/ImportReduction.lean) では同じ項に対して
`Kernel.whnf` と `Kernel.isDefEq` を呼びます。

### 同じ宣言のモジュール番号が変わる理由

`module_index_for` が返す番号は、その環境の `module_names` 配列の添字です。
たとえば Lean 4.37.1 の `Init.Core` を調べると、`Lean.Parser.Tactic.cbv` の出所は
どちらの環境でも `Init.Tactics` です。ただし再検査用のファイルにはデータ出力用の
`Lean.CoreM` も読み込むため、モジュールの並びが変わります。

```mermaid
flowchart LR
  N["Lean.Parser.Tactic.cbv"] --> R["再検査用の番号 3"]
  N --> I["利用側の番号 4"]
  R --> A["再検査用 module_names の 3 番目（0 始まり）"]
  I --> B["利用側 module_names の 4 番目（0 始まり）"]
  A --> T["Init.Tactics"]
  B --> T
```

[ModuleExport](../tools/module_export.rb) は、利用側の並びで各モジュールの公開表と
`import all` で読める宣言を調べ、名前ごとに最初の出所を記録します。
生成コードの補助名には別の表があります。非公開の関数
`_private.Init.Prelude.0.Lean.extractMacroScopesAux` は利用側の
`find_constant` では `nil` ですが、`module_name_for` では `Init.Prelude` が返ります。
このため、名前を型検査で使えるかどうかは `contains_constant?` で確認します。

`ruby tools/module_replay.rb Init.Core --steps=2000000` で、宣言の再検査に続いて
利用側の宣言名と補助名の出所を公式版の `getModuleIdxFor?` と照合できます。

### meta import でモジュール番号が一つずれる理由

`Init.SizeOf` は `Init.Tactics` を非公開で読み込みます。
利用側から `Init.SizeOf` を通常の方法で読み込むと、宣言の表は四つです。
`meta import` に変えても見える宣言の表は四つですが、コンパイル時の実行に
`Init.Tactics` の中間表現（IR）が必要になるため、モジュール番号は五つ使います。

```mermaid
flowchart LR
  P["0 Init.Prelude"] --> C["1 Init.Coe"] --> N["2 Init.Notation"]
  N -->|通常| S["3 Init.SizeOf"]
  N -->|meta| T["3 Init.Tactics の IR"] --> M["4 Init.SizeOf"]
```

矢印は番号を割り当てる順です。[ImportGraph#plan](../lib/import_graph.rb) は
依存先を先に処理するため、スタックに「親の名前を記録する」という作業を残します。
Ruby の配列では `pop` が末尾を取り出すので、依存先を逆順に積むと、先に書かれた
依存先から処理できます。後から `import all` で読める範囲が広がる場合は
依存先を再訪し、登録済みの名前は元の番号に残します。

`plan.names` は IR だけのモジュールも含む配列で、`plan.access` は宣言を読める
モジュールだけのハッシュです。新形式では Ruby が計算した配列を Lean の
`IMODULES` と照合します。古い保存データは `meta` の指定を含まないため、
当時の配列をそのまま使います。

### 宣言が見えない名前の出所を探す

Lean 4.37.1 で `Init.SizeOf` を `meta import` すると、
`Lean.Parser.Syntax.exact?` の出所は `Init.Tactics` と分かります。
ところが、この名前を定数として使うための型は読み込まれていません。
出所を調べる `module_name_for` と、宣言を探す `find_constant` は
別々の問いに答えています。

```mermaid
flowchart TD
  A["モジュール番号の小さい順に調べる"] --> B{"この経路で IR が必要か"}
  B -->|いいえ| C[".olean の補助名"]
  B -->|はい| D{"対応する .ir があるか"}
  D -->|いいえ| C
  D -->|はい| E[".ir の補助名"]
  C --> F["初めて見た名前だけ番号を記録"]
  E --> F
  F --> G["補助名から出所を引ける"]
```

[ImportGraph::Plan#extra_origins](../lib/import_graph.rb) は Ruby のハッシュで
最初の番号を保持します。`origins[name] ||= index` は番号が 0 でも正しく動きます。
Ruby では 0 が真として扱われるからです。

通常の `import all` は対象モジュールの IR を要求します。依存先まで同じ扱いに
なるかは、各辺の `import all` 指定によります。一方、`meta import` の実行には
非公開の依存先の IR も必要です。各モジュールで .ir の一覧を選んだら、
.olean の一覧は足しません。両方の出所が登録されている場合、
[`module_index_for`](../lib/environment.rb) はコード生成用の名前なら補助名の表を、
それ以外の名前なら宣言の表を先に調べます。

### 空のモジュールを読み込むと商型の簡約が有効になる

Lean 4.37.1 の `finalizeImport` は、通常は `Init.Prelude` が商型を初期化すると想定し、
直接の import が一つでもあれば `quotInit` を有効にします。この前提を調べるため、
自動で `Init` を読み込まない [EmptyImport.lean](../tools/EmptyImport.lean) を用意しました。
このファイル自身も宣言を一つも追加しません。

```mermaid
flowchart TD
  I["直接 import した数"] -->|0| A["quotInit は false"]
  I -->|空のモジュールを1つ| B["quotInit は true"]
  A --> C["Quot.ind の適用が残る"]
  B --> D["Quot.mk の代表元 7 を取り出す"]
  B --> E["Quot の名前検索は nil"]
```

[比較試験](../tools/import_graph_probe.rb) では `Quot.ind` の場合分けの関数に
恒等関数を渡し、代表元を 7 にした式を直接組み立てます。
この式は、型検査を省いて弱頭簡約の動作だけを観察するための入力です。
7 が得られても、空のモジュールに `Quot` の型情報が追加されたことにはなりません。

`ruby tools/import_graph_probe.rb` を実行すると、試験用モジュールを一時ディレクトリに
コンパイルし、次の 4 項目を `IMPORTQUOT` 行に出力します。

| 直接 import した数 | 商型の簡約が有効 | Quot を検索できる | 結果が 7 |
|---:|---|---|---|
| 0 | false | false | false |
| 1 | true | false | true |

### 安全性は定数を直接参照したときに検査する

型検査の途中で同じ定数に出会っても、どこからその名前を得たかで処理が変わります。
[公式版との比較](../tools/TrustedImport.lean) では、自然数型の別名
`HiddenNat` を `unsafe` または `partial` として定義します。

```mermaid
flowchart TD
  A["安全な公理 trustedX の型に HiddenNat と書く"] --> B["infer_constant が参照を検査"]
  B --> C["登録を拒否"]
  D["検査を省いて trustedX を取り込んだ環境"] --> E["新しい定義の本体に trustedX と書く"]
  E --> F["trustedX 自身は安全な公理"]
  F --> G["推論した HiddenNat と要求された Nat を比較"]
  G --> H["HiddenNat を展開すると Nat なので一致"]
```

下の経路は、入力をすでに信頼していると仮定した実験です。
`add_decl_without_checking` を使うと、通常なら拒否される公理も登録できてしまいます。
外部から受け取った宣言を検証する目的には `add_decl_core` を使ってください。

[Ruby の lookup](../lib/environment.rb) では、宣言に書かれた定数の型を調べるときに
`check_access` が安全性を検査します。比較中に `body: true` で既存の定義を開くときは、
既存の型の中に現れた定数を新しい直接参照として数えません。
この区別は、関数の型を展開して引数と戻り値の型を調べる場合にも適用されます。

`ruby tools/trusted_import_probe.rb` の末尾に出る `ACCESS` 行の二つの真偽値は、
順に直接の登録が成功したか、取り込み後の型比較が成功したかを示します。
両方の安全性区分で `false true` になります。

### 帰納型が参照できない名前を成分ごとに調べる

カーネルは入れ子の帰納型を検査するとき、`_nested` で始まる階層に一時的な補助型を作ります。
利用者の宣言からこの補助型に直接アクセスできると、補助型を元の型に戻す前後で
同じ式の型が変わるおそれがあります。そこで補助型を作る前に、型と構成子の式を調べます。

```mermaid
flowchart TD
  A["型と構成子の式をたどる"] --> B["定数名または射影の構造体名"]
  B --> C["名前の最初の成分を読む"]
  C --> D{"成分が _nested と一致するか"}
  D -->|はい| E["予約された階層への参照を拒否"]
  D -->|いいえ| F["次の参照を検査"]
```

Ruby の文字列で名前を渡すとき、`« »` は一つの成分を囲みます。
次の表では、この予約名の検査だけに注目します。

| 名前 | 最初の成分 | 結果 |
|---|---|---|
| `_nested.X` | `_nested` | 拒否 |
| `«_nested».X` | `_nested` | 拒否 |
| `_nested.3` | `_nested` | 拒否 |
| `«_nested.X»` | `_nested.X` | 通過 |
| `Outer._nested.X` | `Outer` | 通過 |

[Names.first_component](../lib/names.rb) が引用符を読み、
[validate_closed](../lib/diagnostics.rb) が予約された階層かどうかを判定します。
射影 `proj(name, index, value)` の `name` は式の子ノードには現れないので、
射影そのものを訪れたときに確認します。
`ruby tools/parameter_probe.rb` の `PARAM reserved` 行で公式版と比較できます。

### 入れ子の帰納型を検査する順序とハートビート

次の型の再帰先はリストの要素にあります。

```lean
inductive CostTree where
  | mk : List CostTree → CostTree
```

[expand_nested](../lib/nested.rb) は、検査中だけ `List CostTree` を新しい型に
置き換えます。図ではこの補助型を `Children` と呼びます。リストの型引数を
`CostTree` に固定すると、二つの構成子の型が次のように決まります。

```mermaid
flowchart TD
  A["mk : List CostTree → CostTree"] --> B["mk : Children → CostTree"]
  C["List.nil"] --> D["nil : Children"]
  E["List.cons"] --> F["cons : CostTree → Children → Children"]
  B --> G["CostTree と Children を相互帰納型として検査"]
  D --> G
  F --> G
  G --> H["補助型と構成子を元の式に戻す"]
  H --> I["CostTree.rec と CostTree.rec_1 の型と計算規則を再検査"]
```

`Children` は公開されません。リストを処理する再帰子は `CostTree.rec_1` として残り、
その計算規則は `List.nil` と `List.cons` に対応します。
共通パラメータを持つ型では、補助型に渡された実引数を使って元の式を復元します。

この検査順序は資源制限にも影響します。例えば、最初から `List CostTree` を使って
再帰子を検査すると、型引数の検査が繰り返され、以前の Ruby 版は 522 回を要しました。
補助型を使うと、相互帰納型の検査に 178 回、元の `List CostTree` に 4 回、
復元後の宣言の検査に 309 回を使い、合計は 491 回になります。

| mk の引数 | Lean 4.37.1 と Ruby で受理される最小の上限 |
|---|---:|
| `CostTree` | 50 |
| `List CostTree` | 491 |
| `List (List CostTree)` | 1,123 |
| `Nat → List CostTree` | 541 |
| `List (CostTree α)`（共通パラメータ α がある場合） | 679 |
| `List (CostTree α β)`（共通パラメータが 2 個） | 786 |
| `(n : Nat) → CostBox CostTree n`（添字付きの箱） | 459 |

`ruby tools/nested_cost_probe.rb` を実行すると、[Lean 側](../tools/NestedCost.lean) は
毎回新しいスレッドで宣言を検査し、二分探索で最小の上限を求めます。
Ruby 側では実測した回数と、それより 1 小さい値でそれぞれ検査します。
この 7 例が一致しても、すべての宣言の消費量が一致するとは限りません。

### 箱の中身の型と添字を分ける

`Box α n` の α は箱の中身の型、n は箱ごとに変わる添字です。
ここでは `Box.pack` が作る箱の添字を `Nat.zero` に固定します。
木の構成子 `node` は、数 n と、その n に対応する箱を受け取ります。

```mermaid
flowchart TD
  A["node の引数 Box Tree n"] --> B["Box Tree を補助型 Aux に置換"]
  A --> C["添字 n はそのまま保持"]
  B --> D["Aux n"]
  C --> D
  D --> E["木と箱を相互帰納型として検査"]
  E --> F["再帰子の型で Box Tree n に復元"]
```

[replace_container_prefix](../lib/nested.rb) は、Ruby の配列で表した関数適用を
右端からほどきます。`Box Tree` が見つかったら、取り外した n を `Aux` に付け直します。
この時点で添字の中には入りません。添字自体の型は後で構成子の検査時に調べます。

[実行例](../test/nested_test.rb) では、葉を 8 と数え、箱を開けるたびに 1 を足します。
`node 0 (Box.pack leaf)` は 9 に簡約されます。一方、同じ箱を
`node 1` に渡すと、必要な型は `Box Tree 1`、実際の型は `Box Tree 0` なので失敗します。

### 復元中に α と β を取り違えない仕組み

束縛変数の番号は、一番近い束縛から 0、1、2 と数えます。
たとえば、α と β を受け取った後でさらに x を受け取ると、次のように番号が変わります。

```mermaid
flowchart TD
  A["外側の α と β を取り出す"] --> B["保存した型 List (CostTree #1 #0)"]
  B --> C["内側で x を束縛する"]
  C --> D["shift で両方の番号を 1 増やす"]
  D --> E["List (CostTree #2 #1)"]
  E --> F["#2 は α、#1 は β、#0 は x"]
```

[restore_nested_term](../lib/nested.rb) は先頭の 2 個の束縛を保存してから本体をたどります。
補助型や補助構成子の先頭 2 引数を取り除き、保存した型を現在の深さに合わせて復元します。
3 個目以降の引数はすでにその場所で書かれているので、番号を変えずに付け直します。
外側の束縛が足りない場合と、補助型や補助構成子の引数が足りない場合は、
[別々のエラーとして検査します](../test/nested_test.rb)。

### エラーが起きた時点の補助型を調べる

型宣言では `(x : Type)`、最初の構成子では `{first : Type}`、次の構成子では
`(later : Type)` と書いたとします。どちらの構成子にも、同じ木を格納するリストが
登場します。波括弧は呼び出し時に省略できる暗黙引数を表します。

```mermaid
flowchart TD
  A["SnapTree の引数は x"] --> B["node で List (SnapTree first) を発見"]
  B --> C["補助型に first と暗黙指定を保存"]
  C --> D["later でも同じ補助型を使う"]
  D --> E["bad が未知の定数 MissingSnap を参照"]
  E --> F["例外の環境に SnapTree と _nested.List_1 が残る"]
  E --> G["呼び出し元は登録前の環境に戻る"]
```

[ContainerUse](../lib/nested.rb) は、容器の型を `instance` に、その型が初めて現れた
構成子のシグネチャを `source` に保存します。共通パラメータの名前は容器の同一性を
判定するときには無視しますが、補助型を組み立てるときには `source` から取り出します。
このため補助型の引数は `{first : Type}` のままです。

`ruby tools/nested_names_probe.rb` は [Lean](../tools/NestedNames.lean) と
[Ruby](../tools/nested_names_probe.rb) で意図的に最後の構成子を失敗させます。
出力の `snapshot` 行で、親の `x false` と補助型の `first true` を見比べてください。
真偽値は暗黙引数かどうかを示します。両方の型に構成子の名前一覧がありますが、
この段階ではまだ個々の構成子を定数として利用できません。

### リストの中に関数があるときの再帰判定

木の構成子 `FlagTree.node` が `List (Nat → FlagTree)` を受け取る例を考えます。
リストの各要素は、自然数を渡すと子の木を返す関数です。
型を展開すると、補助型の `cons` がその関数を直接受け取ります。

```mermaid
flowchart TD
  A["node の引数 List (Nat → FlagTree)"] --> B["リストを補助型に展開"]
  B --> C["cons の先頭引数 Nat → FlagTree"]
  C --> D["isRec と isReflexive をともに true と記録"]
  D --> E["登録成功時の型情報"]
  D --> F["再帰子の名前が衝突したときの例外の型情報"]
```

[recursion_flags](../lib/inductive.rb) は、展開したグループの全構成子について、
引数の型に同じグループの型が現れるかを調べます。現れれば `isRec` が真になります。
さらにその引数の型が Π で始まる場合は `isReflexive` も真になります。
普通の `List FlagTree` では `cons` の先頭引数が木そのものなので、後者は偽です。

`ruby tools/nested_names_probe.rb` の `NESTNAME flags` 行では、
`plain` と `function` のそれぞれについて、登録成功時の `ok` と
名前が衝突したときの `collision` を比較できます。最後の 2 列が順に
`isRec` と `isReflexive` です。

### 補助型の構成子名をどう決めるか

`BagTest α` の構成子を `BagTest.mk` とします。これを `BagTest NameTree` として
入れ子にすると、検査中だけ使う補助型にも構成子が必要です。
[expand_nested](../lib/nested.rb) は構成子名の先頭にある型名を補助型名に置き換えます。

```mermaid
flowchart TD
  A["構成子の名前"] --> B{"先頭の階層が BagTest か"}
  B -->|"BagTest.More.mk"| C["_nested.BagTest_1.More.mk"]
  C --> D["相互帰納型として検査"]
  D --> E["計算規則の名前を BagTest.More.mk に戻す"]
  B -->|"makeBag"| F["makeBag のまま"]
  F --> G["元の構成子と衝突するので拒否"]
```

型を最初に登録する段階では `makeBag` という名前も使えます。
失敗するのは、その型を別の帰納型の中で使い、補助構成子を追加する段階です。
この違いは [NestedNames.lean](../tools/NestedNames.lean) で実際に二つの宣言を
順に登録して確かめられます。

| 型名 | 元の構成子名 | 補助構成子名または検査結果 |
|---|---|---|
| `BagTest` | `BagTest.mk` | `_nested.BagTest_1.mk` |
| `BagTest` | `BagTestX.mk` | 先頭の成分が異なるので重複 |
| `BagTest` | `«BagTest.mk»` | 全体が一つの成分なので重複 |
| `BagTest.3` | `BagTest.3.mk` | `_nested.BagTest.3._1.mk` |

最後の行では、数値の成分 `3` を保ち、その後に文字列の成分 `_1` を追加します。
`ruby tools/nested_names_probe.rb` は通常の例に加え、型引数に
`NameTree → Nat` を渡す例も検査します。後者では関数の引数側に再帰先が現れるため、
正値性のエラーに表示された補助構成子の名前まで比較できます。

### エラー文から元の名前を復元できない理由

`Diag.«a.b»` の末尾はドットを含む一つの成分です。
`Diag.a.b` とは別の定数として登録でき、それぞれに別の型を持たせられます。
ところが C++ の `display_name_core` は、文字列の成分を空文字のときだけ
引用します。次の二つの名前は、エラー文の中では同じに見えます。

```mermaid
flowchart LR
  A["Diag.«a.b»"] --> B["環境で検索 → Sort 1"]
  C["Diag.a.b"] --> D["環境で検索 → Nat"]
  A --> E["Names.kernel_display"]
  C --> E
  E --> F["エラー文の表示はどちらも Diag.a.b"]
```

このため [名前の表示処理](../lib/names.rb) はメッセージを作る時点で呼びます。
例えば `Diag.«42»` の表示は `Diag.42` ですが、検索には文字列の
`42` と数値の `42` の区別が必要です。空文字の `Diag.«»` は引用符が残ります。

`ruby test/nested_test.rb -n /kernel_display/` で図の例を実行できます。
`ruby tools/nested_names_probe.rb` の `NESTNAME diagnostic` では、
構成子名の重複、戻り値の誤り、宇宙の上限超過、予約名の参照、
宇宙パラメータの未宣言と重複について、6種類の名前で公式のエラー文と照合します。
