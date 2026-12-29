# 公式テストを Ruby で再検査する

### 命題の判定を二方向から確かめる

[Levels.lean](../tools/Levels.lean) と [level_probe.rb](../tools/level_probe.rb)
は各ケースで空の環境に型 P と定数 p, q を登録する。
`PROPSORT imaxZero true true` の最初の真偽値は p と q の定義的等価性、
次は p を本体とする定理の受理を表す。7 ケースで両方を照合する。
定理の拒否はエラーの種類まで調べる。

結果が同じでも、不要な計算が紛れ込むことがある。
`ruby test/diagnostic_test.rb -n /discarded/` は Ruby の TracePoint で
この例の比較と登録中に宇宙レベルの正規化が呼ばれないことを確かめる。

[実装ガイド](guide.md) ・ [実行スクリプト](../tools/upstream.rb) ・ [変換コード](../tools/Export.lean)

Ruby、curl、elan で管理した Lean 4.37.1 を用意し、リポジトリ直下で実行します。

```sh
elan toolchain install leanprover/lean4:v4.37.1
ruby tools/upstream.rb
```

初回は [Lean 4 の tests/elab](https://github.com/leanprover/lean4/tree/6be762c4573d467cf3159beda61a8e74cc269a36/tests/elab) から8ファイルを tmp に取得します。再実行時も SHA-256 を照合します。ハッシュが一致しない場合は停止します。ローカルで修正したファイルがあれば別の場所に保存してから、該当するキャッシュを取り除いて再取得してください。

| ファイル | 使う箇所 | Ruby が確認すること |
|---|---|---|
| kernelMaxRecDepth.lean | mkDeepNat の定義 | 推論の深さ20件、自然数の比較の深さ52件、ハートビートの両端2件と境界10件 |
| Limits.lean | Π の引数側と注釈付きの戻り値側 | 7～1,024段と深さ上限3種類の42件 |
| Limits.lean | let の型と値の入れ子 | 14～1,024段と深さ上限3種類の42件 |
| Limits.lean | let と加算の交互の入れ子 | 6～1,024段と深さ上限3種類の21件 |
| Limits.lean | 注釈と関数適用の交互の入れ子 | 7～1,024段と深さ上限3種類の15件 |
| Limits.lean | 左結合の関数適用 | 引数15～1,024個と深さ上限3種類の15件 |
| Limits.lean | 射影を挟む自然数の比較 | 1,024段の深さ超過・一致・型不一致を8件で照合 |
| kernelInterrupt.lean | ファイル全体を Lean で実行 | 中断済みの宣言を拒否 |
| inductive1.lean | L1 と L2 と各コンストラクタ | Ruby が生成した再帰子2個の型と公式の型を比較 |
| kernel1.lean | a1〜a3 と期待値2件 | 100 + 100 は 200 と等しく、20 と異なる |
| kernel2.lean | c1、c2 と期待値1件 | 30000000000 + 10000000000 は 40000000000 と等しい |
| eta.lean | aux1〜aux5 | 関数定義5個の型。上流の η 変換ログは比較しない |
| etaFirst.lean | ソース全体 | tst2〜tst10 の9証明。p と pAdd は公理 |
| proofIrrelFVar.lean | ソース全体 | ex の宇宙変数を 0、1 に具体化した2証明 |

## どこまでを誰が検査するか

```mermaid
flowchart TD
  F["固定コミットのファイル"] --> H["SHA-256 を確認"]
  H --> S["選んだソースと出力処理を tmp/Run.lean に結合"]
  S --> L["Lean.CoreM を読み込み Lean で処理"]
  L --> J["名前・型・本体を JSON に出力"]
  J --> T["Ruby が数値記法や演算の辞書を含む項を読む"]
  T --> K["declare が本体から型を再推論"]
  K --> R["定義10件と証明11件を検査"]
  H --> E["元コメントから期待値3件を抽出"]
  R --> C["Ruby の等価判定と照合"]
  E --> C
```

Lean は構文解析、暗黙引数の補完、証明項生成を担当し、Lean 自身も宣言を検査します。Ruby には判定結果を渡さず、項の木と期待する型を渡します。たとえば a1 の本体は数値 200 に前計算せず、二つの 100 を加える式として渡します。

型クラス探索は Lean が担当します。Ruby は選ばれた辞書と射影をそのまま受け取り、[教材用の型クラス](../lib/numeric_classes.rb) の定義を使って検査します。具体例は[第142章](advanced.md)を参照してください。

`ruby tools/numeric_class_probe.rb` は公式の Init.Prelude を読み、数値記法と演算に使う13定義の本体と展開ヒントを比較します。宇宙変数は宣言順に対応付け、本体の束縛名と暗黙引数の指定は比較から除きます。

### 実行結果の読み方

| 出力 | 件数 | 条件 |
|---|---:|---|
| signature | 73 | 標準定数の型を宇宙変数を保持して比較 |
| matched | 14 | L1、L2、Arbor、Row、Forest、EvenBag、OddBag、Grove、ExprTree、BlockTree の再帰子と補助再帰子の型を多相のまま比較 |
| polymorphic | 1 | ex の型と証明項を宇宙変数を残して検査 |
| upstream checked | 21 | 公式テスト由来の定義10件と証明項11件 |
| upstream assumed | 2 | 型だけを登録した p と pAdd |
| lesson checked | 29 | [教材用の宣言](../tools/Cases.lean)28件と Lean が作った補助証明1件 |

signature の対象には商型、等式、再帰子、配列、文字列、固定幅整数の宣言が含まれます。全件は [upstream.rb の signatures](../tools/upstream.rb) にあります。matched では [FamilyBlock](../tools/family_block.rb) が各帰納型の型とコンストラクタを読み込み、Ruby 側が生成した再帰子の型と比較します。計算は別に [Ruby のテスト](../test/extended_test.rb) で確認します。

等価性の判定では次の3行が出ます。

```text
a1 =?= a2 -> true
a1 =?= a3 -> false
c1 =?= c2 -> true
```

これは選択した宣言の再検査です。上流のテストスイート全体の合格率は測定していません。たとえば kernel2 の部分関数、文字列や文字の評価は対象外です。再帰子の計算と拒否例は [Ruby 単体テスト](../test/all.rb) で補います。

## 実験の注意点

`whnf` と `equal_terms?` は型検査済みの項を前提にします。検査の入口には閉じた型と本体を渡す `declare` を使います。公開 API の配列は登録後に変更しないでください。大きな再帰の制限や悪意ある入力への防御はありません。

## 宣言の受理・拒否を直接比較する

`ruby tools/parameter_probe.rb` で単独実行できる。upstream.rb の末尾からも呼び出す。[Parameters.lean](../tools/Parameters.lean) は式を組み立てて Environment.addDeclCore に渡す。各ケースで元の環境を使うため、同じ名前の再登録による失敗を避けられる。

[比較コード](../tools/parameter_probe.rb) は PARAM の全100行を照合する。
最初の4例では構成子のパラメータの型と戻り値の引数をそれぞれ恒等関数で包むかを変える。
mutual の2例では二番目の型で共通パラメータの型を Nat に変更するかを変える。
field の deep と deepNegative は注釈を2,048段重ね、safe と unsafe の判定、分岐の引数数、
再帰性を比較する。invalid の11例では例外の種類と、other の場合は診断文も照合する。
深い式の走査と診断順序は発展編第153節を参照。
containers の5例では補助型、motive、分岐の数、二番目の補助再帰子の有無、
構成子と再帰子に保存された束縛名と暗黙指定を比較する。発展編第154節で計算例を示す。

### 再帰子の生成に誤りがある場合

`ruby test/registration_test.rb -n "/generated_rule|nested_rule/"` で、
計算規則の生成処理だけを意図的に壊した二つの検査器を試す。
一つは簡約前後で型が変わり、もう一つは入れ子を復元した規則の右辺で引数の型が合わない。
どちらも拒否後に元の定数一覧が保たれ、同名の宣言を登録できることを確認する。
発展編第155節に、二つの検査が必要な理由と正常な計算規則の例を示した。

## 定義的等価性を直接比較する

[CompareNat.lean](../tools/CompareNat.lean) は自然数変数をラムダで束縛し、Kernel.isDefEq に二つの関数を渡す。左右の項と公式判定を一緒に出力する。Ruby 側で同じ項を型検査し、等価性を比較する。conversion の25行は等しい例17件と等しくない例8件である。[第143章](advanced.md) では変数を含む算術と比較を扱う。最後の2件では、同じ番号の変数を証明と自然数で使い分ける。

## 公式の自然数演算で弱頭正規形を照合する

```sh
ruby tools/nat_head_probe.rb
```

Lean 4.37.1 の `Init.Data.Nat` から必要な宣言を取り込む。
再実行時は同じ版の `modules.jsonl` と `modules.jsonl.header` がそろっていれば
`--reuse` で再利用できる。ヘッダーを保存していない旧版の出力は、最初に
オプションなしで作り直す。[第145章](advanced.md) では14演算の出所を
照合するために使うモジュール番号の仕組みを説明する。比較対象の型、
弱頭正規形、等価判定は毎回 Lean で計算する。
実測では 361 件の宣言を検査し、53 件の生成物を照合した。依存先の
公理は `propext` と `Classical.choice` だった。
成功時は型と弱頭正規形の組が126件、等価判定が25件と表示される。
後者は教材用環境でも試した同じ25件である。弱頭正規形に差があれば
`tmp/Nat.mul-nz.json` などに公式版、Ruby 版の順で両方の木を保存する。
[第144章](advanced.md) では変数を含む掛け算を例に解説する。

## 親と子の定数を照合する

`ruby tools/quotient_probe.rb` の `QENV` 行では、空の環境に等式を登録した親と、
そこに商型を登録した子を比較する。公式の定数表から名前を列挙し、Ruby の
`each_constant` が返した名前を並べ替えて照合する。親の3定数、子の7定数に加え、
両方の商型初期化フラグを検査する。[第146章](advanced.md) では Nat も含めて
別々の枝を作る例を示す。

## 相互定義と安全性区分

`ruby tools/safety_probe.rb` で86件を比較する。[Lean 側](../tools/Safety.lean) では Environment.addDeclCore で宣言を登録し、射影には Kernel.check を使う。[Ruby 側](../tools/safety_probe.rb) でも同じ型と本体を組み立てる。射影の6件は[第139章](advanced.md)を参照。

single は一要素の相互定義、header は同一グループの名前を型で使用、forward は後続の名前を本体で使用、self は自己参照、duplicate は名前の重複を試す。safe は相互定義グループの区分として許されない。partial と unsafe にはさらに登録済みの型の展開と、各区分からの参照の4件ずつがある。

singleClosed と singleSelf は単独定義の正常例と自己参照を試す。singleRef は
すでに登録済みの同じ安全性区分の型を単独定義で参照する。unsafeAxiom と
opaqueType、opaqueBody、opaqueClosed では公理と不透明宣言の検査範囲を比べる。
[第38章](advanced.md) に宣言ごとの検査順を図示した。

帰納型については safe と unsafe で各10件を調べる。負の位置への出現、
誤った戻り値、過大な宇宙、共通パラメータの変更の4件に加え、型・コンストラクタ・
再帰子を safe と unsafe の両方から参照する6件を比較する。[第39章](advanced.md)
では負の位置に型が現れる具体例を追える。

## 深さ制限と中断

[比較スクリプト](../tools/limit_probe.rb) は公式の mkDeepNat を [Limits.lean](../tools/Limits.lean) と組み合わせる。Nat.succ の段数を 15、16、31、32、8000、深さ設定を 1、2、256、100000 に変えた20組で、受理と深さ超過を区別する。8000段でのハートビート上限は 1 と 10000000 の二つを試す。両端の結果の一致は途中の全しきい値の一致を意味しない。

FRESH 行では段数 n を 0、1、15、512、8000 とし、上限を 3n + 2 と 3n + 3 に設定する。
各回を新しいスレッドで始め、前者が時間切れ、後者が成功になることを比べる。
SHARED 行は同じスレッドで一つの公理を元の環境に7回登録し、時間切れの後にも
累計が引き継がれることを検査する。計算の内訳は[第85節](advanced.md)に示す。

COST 行ではラムダ式、依存関数、let、射影、注釈付きの引数、帰納型宣言など129例を扱う。
ELIM 行では命題の再帰子が持つ宇宙パラメータの数を6例で比較する。
公式版は毎回新しいスレッドで上限を 1 から 150 まで順に試し、初めて時間切れ以外の結果が出た値を返す。
Ruby 版は制限なしで消費量を測り、その値と一つ下の値で再検査する。
第86節で部分式の共有、第151節で入れ子の let と射影の例を追える。
第152節では K 規則と構造体の η 展開を使う宣言の最小予算を比較する。

中断の公式テストは別タスクでのトークンの通知と例外種別も検証する。Ruby 側は中断済みの状態で同じ宣言を検査し、Interrupted を確認する。Ruby のコールバックは Lean のスレッド間通知を再現するものではない。

## 局所定義の型を直接比較する

[LetCases.lean](../tools/LetCases.lean) は Kernel.check に16個の項を渡す。受理した12件は推論された型の木を JSON に変換して Ruby の結果と比較する。定義的に等しくても構造が違えば不一致になる。拒否した4件は Ruby 側の拒否を確認する。例外の種類や文言はこの比較の対象に含めない。

## 宣言エラーの種類を比較する

`ruby tools/diagnostic_probe.rb` では [Diagnostics.lean](../tools/Diagnostics.lean) が Environment.addDeclCore に渡した25件を Ruby でも検査する。正常例5件と拒否例20件について、DIAG の末尾に受理結果または例外種別を出力する。比較するのは例外の分類であり、引数や表示文言は含めない。other は束縛外変数や宇宙引数の個数違いなど、専用の例外種別がない場合に使う。

## Std.HashMap の挿入後に検索する定理を検査する

```sh
ruby tools/module_replay.rb Std.Data.HashMap.Lemmas --only=Std.HashMap.get?_insert --only=Std.HashMap.getElem?_insert_self --steps=2000000
```

前者は挿入したキーと検索キーが一致すれば新しい値を返し、異なれば元の表を
検索した結果を返すという定理。後者は同じキーで検索する場合を扱う。
どちらもキーの比較が同値関係であり、同値なキーのハッシュ値が等しいと仮定する。

進捗は `tmp/Std.Data.HashMap.Lemmas/selected-progress.jsonl` に検査順で残る。
`failed` はその宣言の失敗、`blocked` は必要な宣言を利用できないことを示す。
`visited` は訪問済みの件数で、成功数とは限らない。終了コードが 0 であることと、
同じディレクトリの `selected.json` で両方の定理が `checked` になったことを確認する。

Lean 4.37.1 の実測では、両定理を含む 3,199 件が `checked`、210 件が
`generated`、3 件が `primitive`、3 件が `assumed` だった。公理は
`Classical.choice`、`Quot.sound`、`propext`。第138章の操作の定義と
依存先が重なるので、二つの試験の件数は合算しない。

## Init.Prelude の全宣言を検査する

Lean 4.37.1 を使い、リポジトリ直下で実行する。

~~~sh
ruby tools/module_replay.rb --negative
~~~

通常の検査だけなら --negative を省く。tmp/Init.Prelude/modules.jsonl は Lean の出力、tmp/Init.Prelude/replay.json は
正常入力に対する Ruby の検査記録である。いずれも再実行で上書きする。

| 記録 | 件数 | 検査内容 |
|---|---:|---|
| checked | 2,051 | 定義1,744、帰納型127、定理164、不透明宣言16 |
| generated | 285 | コンストラクタ156と再帰子129の型を照合 |
| primitive | 4 | Quot、Quot.mk、Quot.lift、Quot.ind の型を照合 |
| assumed | 11 | 型を検査し、公理名の一覧を照合 |

unsafe と partial は区分を保って登録する。公理には sorryAx も含む。
[処理の図解](advanced.md) の第26節も参照。Lean が出力した宣言を入力とするため、
.olean の読み込み、メタデータの保存、不正な入力全般の拒否を保証する試験ではない。

## import 先も含めて検査する

~~~sh
ruby tools/module_replay.rb Init.Core
ruby tools/module_replay.rb Init.Data.Nat.Basic
ruby tools/module_replay.rb Init.Data.List.Basic
ruby tools/module_replay.rb Init.Data.List.Lemmas
~~~

各行は独立に空の環境から始める。依存先の宣言を含むため、行ごとの件数は足し合わせない。
出力は tmp/モジュール名/ に保存する。modules.jsonl の各行はモジュール名と宣言のペアで、
replay.json は重複をまとめた後の宣言名ごとの結果である。

| モジュール | 型・本体 | 生成した型 | 商型 | 公理 | 合計 |
|---|---:|---:|---:|---:|---:|
| Init.Core | 4,040 | 437 | 4 | 12 | 4,493 |
| Init.Data.Nat.Basic | 4,931 | 439 | 4 | 12 | 5,386 |
| Init.Data.List.Basic | 5,706 | 477 | 4 | 12 | 6,199 |
| Init.Data.List.Lemmas | 12,959 | 658 | 4 | 12 | 13,633 |

Init.Core で propext が加わる。上記の四つと Init.Prelude は件数と公理名の両方を照合する。
Init.Data.List.Lemmas の依存関係をたどると自身を含む88モジュールになり、うち宣言を持つ85モジュールの13,644件から同一内容の重複11件をまとめ、
13,633宣言を検査した。内訳は定義7,290、帰納型283、定理5,284、不透明宣言102、コンストラクタ373、再帰子285、商型4、公理12。failed はその宣言の失敗、
blocked は依存先を登録できなかった状態を表す。両者を分けて原因を調べる。

## 自然数のサイズ制限を比較する

ruby tools/upstream.rb に含まれる [NatSizeProbe](../tools/nat_size_probe.rb) は
Lean の子プロセスだけに LEAN_NAT_MAX_SIZE を設定し、8 バイトと 16 バイトで各17件を照合する。
SIZE 行は処理完了を ok と記録し、拒否時には例外の種類と診断文全体を比較する。
等価性の判定が false でも、例外なく判定できれば ok になる。累乗の見積もりは発展編第148節を参照。
さらに各上限で PROOF の2件を比較する。再帰回数の計算が上限に触れる場合も、
同じ命題の証明なら true、異なる命題なら false になることを確認する。
Ruby 側は Checker の nat_max_bytes 引数で同じ上限を指定する。
単独で実行するには次のコマンドを使う。

~~~sh
ruby -r./tools/nat_size_probe -e "NatSizeProbe.compare"
~~~

## 帰納型と商型の登録条件を比較する

~~~sh
ruby tools/parameter_probe.rb
ruby -r./tools/quotient_probe -e "QuotientProbe.compare"
~~~

どちらも ruby tools/upstream.rb に含まれる。PARAM の37件は型の簡約位置、共通パラメータ、宇宙変数の命名、
相互帰納型の除去先、同じブロックのコンストラクタの可視性を調べる。
QUOT の15件では Lean の空の環境を作り、Kernel.Environment.addDeclCore に直接
宣言を渡す。既存の Eq や Quot を暗黙に利用しないため、コンストラクタ数や型を変えた
条件でも比較できる。出力の false は公式と Ruby がともに登録を拒否したことを示す。
結果が食い違う場合は、比較スクリプトが非ゼロで終了する。

## 配列の補助定理を検査する

`ruby tools/import_graph_probe.rb` の `IMPORTMETA` は `Init.SizeOf` の
モジュール番号が通常の読み込みで 3、`meta import` で 4 になることを照合する。
どちらも宣言を読めるモジュールは四つである。[読み込み順の図解](advanced.md#meta-import-でモジュール番号が一つずれる理由)を参照。

`IMPORTEXTRA` は [補助名の出所](advanced.md#宣言が見えない名前の出所を探す) を検査する。
Lean は各モジュールの .olean と .ir の候補を `IRNAMES` に出力する。
Ruby が計算した名前と番号の組を、公式の検索結果 `IEXTRA` と全件照合する。
古い保存データに `IRNAMES` がなければ従来の番号を使うため、独立した照合には再抽出が必要となる。

`ruby tools/import_conflicts_probe.rb` は一時ディレクトリで共通の述語を用意し、
同名の宣言を持つ12個のモジュールを Lean でコンパイルする。各モジュールを
単独で読み込んで Ruby への入力を作り、二つずつ読み込んだ公式環境を正解とする。
順序を区別した132組で、拒否理由が名前の衝突であること、または採用した宣言の
型・本体・宇宙パラメータ・宣言種別などが一致することを確認する。
[判定の図解](advanced.md#同じ名前の宣言を読み込める条件)も参照。

同じコマンドの `IMPORTBINDER` は二つのモジュールの
[引数名と暗黙指定](advanced.md#公開する型の引数名はどこから来るか)を比較する。
通常の読み込みでは `false axiom axiom`、内部の証明も読み込むと
`true theorem axiom` となる。末尾の二列は内部用、公開用の順に宣言種別を表す。

`ruby test/module_replay_test.rb -n /last_visible_theorem/` は、抽出順と利用側の
モジュール順を逆にする。採用しなかった証明の型が誤っている場合と、
採用した証明が Lean の選択と違う場合の両方で失敗を確認する。
[第37節の図](advanced.md#同じ定理に二つの証明が届いたら)に実例を示す。

`ruby tools/import_graph_probe.rb` の `IMPORTPROOF` は `List.drop.eq_def` と
依存先の計37宣言を検査する。`Init.Data.Array.GetLit` だけを公開し、
`Init.Data.List.TakeDrop` も内部で読み込む。二つの指定順を入れ替えて再実行し、
公開用と内部用それぞれの証明の本体を公式モジュールから取り出した式と比較する。

~~~sh
ruby tools/module_replay.rb Init.Data.Array.Lemmas --variants
ruby tools/module_replay.rb Init.Data.Array.Lemmas --steps=2000000
~~~

最初のコマンドは別の証明が見つかった6定理とその依存先を検査する。
出力先は tmp/Init.Data.Array.Lemmas/variants.json で、431宣言の内訳は検査374件、
生成した型の照合55件、公理2件。二つ目のコマンドでは全21,634宣言を対象にする。
コミット c76a753 での全件検査は、検査20,928件、生成した型の照合690件、
商型の組み込み宣言4件、公理12件で、失敗と依存先の失敗による保留はともに0件だった。
progress.jsonl は中間経過で、終了時に全件の結果を replay.json に保存する。
宣言ごとの nodes と ref の読み方は図解の第32節を参照。

### Init 全体の検査と失敗分の再検査

`ruby tools/module_replay.rb Init --steps=2000000` は Lean 4.37.1 の
重複を統合した69,422宣言を対象にする。コミット `2ffda21` で空の環境から
全件を一度に処理し、終了コード 0 と replay.json の集計を確認した。
コミット `0d628e7` での再実行でも、以下の件数と再帰子・規則・出所の集計が一致した。
さらに `13ee6a5` のアーカイブで全件を再検査し、ログと `replay.json` を別々に集計して
同じ内訳と公理名を確認した。この版には後から追加した公開範囲の比較は含まれない。

| 結果 | 件数 |
| --- | ---: |
| 宣言を検査して登録 | 67,950 |
| 生成物を照合 | 1,456 |
| 商型の組み込み宣言 | 4 |
| 公理として登録 | 12 |
| 失敗・依存先の失敗による保留 | 0 |

再帰子616件と計算規則843件を照合した。宣言の出所は586モジュールにわたり、
コード生成用の補助名22,854件の出所も確認した。公理の名前は検査スクリプトの
一覧と一致する。これらの公理には `sorryAx` と `propext` が含まれる。

最初の全件検査では Char.Ordinal の証明11件が Ruby のスタックを使い切り、
69件が保留になった。コミット 2ffda21 でこの80件を選び直し、依存先を含む
3,609宣言を再検査した。対象の80件はすべて通った。帰納型とその生成物には
束縛情報を含む新しい出力を使い、他の宣言は先の検査用の出力を使った。
その後に行った全件検査が上表の結果である。

### 文字コードの証明で深い簡約を試す

以下の一行で `Char.ordinal` と `Char.ofOrdinal` の証明を二つ選び、
依存する宣言も検査できる。名前の先頭の `_private` も含めて指定する。

```sh
ruby tools/module_replay.rb Init.Data.Char.Ordinal --steps=2000000 --only=_private.Init.Data.Char.Ordinal.0.Char.ordinal._proof_3 --only=_private.Init.Data.Char.Ordinal.0.Char.ofOrdinal._proof_5
```

この二つは [第73節](advanced.md) の変更前に Ruby のスタックを使い切った。
成功時の内訳は検査2,563件、生成物202件、公理3件、商型の組み込み宣言3件。
モジュール全体の件数とは異なる。

### 文字列とその依存先

`ruby tools/module_replay.rb Init.Data.String.Basic --steps=2000000` は
177モジュールの34,512宣言を検査する。コミット 55719af では検査33,734件、
生成した型の照合762件、商型の組み込み宣言4件、公理12件で、失敗と保留は0件。
再帰子331個の計算規則434件も一致した。第69節の付加情報の比較は
この実行の後に加えた。現在は件数がこの内訳と異なる場合にも失敗する。

### Lean 自身の式を Ruby で調べる

`ruby tools/expression_probe.rb` は Lean 4.37.1 の `Lean.Expr` モジュールを
出力し、式の種類を調べる関数を Ruby カーネルで計算する。初回は依存先も含めて
約 362 MB の宣言ファイルを作る。再実行時は `ruby tools/expression_probe.rb --reuse` で
保存済みの宣言を利用できる。公式カーネルの計算結果は毎回取得する。

最初の入力は `Expr.bvar 0` だ。ここには二つの読み方がある。

| Ruby での表現 | カーネルが調べるもの |
|---|---|
| `var(0)` | 一番近い束縛子が導入した変数。空の文脈では型を決められない |
| `app(const("Lean.Expr.bvar"), nat(0))` | その変数を表すデータ。空の文脈でも型は `Lean.Expr` |

このテストでは下の行の表現を使う。`Expr.isBVar` も Lean が定義した普通の関数なので、
Ruby に式の種類ごとの判定コードを追加せず、帰納型の計算規則で答えを得られる。

```mermaid
flowchart TD
  A["Lean.Expr.bvar 0 を表す閉じた項"] --> B["Lean.Expr.isBVar を適用"]
  B --> C["公式 Kernel.check と Kernel.whnf"]
  B --> D["Ruby kernel_check と kernel_whnf"]
  E["公式の宣言表"] --> F["依存先を空の環境から再検査"]
  F --> D
  C --> G["型 Bool と値 Bool.true を照合"]
  D --> G
```

[公式側の入力](../tools/Expression.lean) は 12 種類の構築子から一例ずつ作り、
各例に 12 個の判定関数を適用する。[Ruby 側](../tools/expression_probe.rb) は
構築子の一覧も照合する。各行の 1 は真、0 は偽を表す。
例えば `Lean.Expr.app 000001000000` では、6 番目の `isApp` だけが真になる。

実測では 144 通りの型と値が一致した。依存先は検査した宣言 464 件と生成物 91 件、
公理 `Classical.choice` と `propext` の計 557 件だった。公理の一覧が変わると検査は停止する。
対象はこれらの関数と依存先であり、モジュール全体の再検査ではない。

### 帰納型とその生成物を選ぶ

`ruby tools/module_replay.rb Init.Core --inductives` は帰納型、構築子、
再帰子を選び、それらが参照する宣言も検査する。たとえば Nat の型には
Nat.rec が現れない。Nat だけを選ぶと、生成した Nat.rec の計算規則を
公式版と照合する機会を逃すため、三種類をまとめて選ぶ。
結果は `tmp/Init.Core/selected.json` に保存する。

`Init`、`Std`、`Lean` の各モジュールを指定できる。
次の例では式・宇宙レベル・リテラルの再帰子を選び、270 宣言と 73 件の生成物を検査した。

```sh
ruby tools/module_replay.rb Lean.Expr --only=Lean.Level.rec --only=Lean.Expr.rec --only=Lean.Literal.rec --steps=2000000
```

Lean 4.37.1 の Init 全体から同じ条件で選ぶと、帰納型614件と
構築子・再帰子1,456件になる。保存済みの公式出力を使って
`ModuleReplay#run` にこの2,070件を渡し、宣言情報の比較も有効にして
検査した。依存先を含む結果は検査4,547件、生成物の照合1,456件、
公理3件、商型の組み込み宣言3件で、失敗と保留は0件だった。
再現するには `ruby tools/module_replay.rb Init --inductives --steps=2000000`
を使う。選択した宣言から参照しない定理などは検査対象に含まれない。

束縛情報を保存するようにした後、公式版から上記の2,070件を再出力し、
それ以外の依存先には以前保存したデータを使って再帰子を比較した。
宇宙パラメータの名前を対応させると、616個の再帰子の型と843件の
計算規則の右辺が、引数名と暗黙指定も含めて一致した。
対象は再帰子の式であり、Init 全体の定理の証明をこの試験で検査したわけではない。

### 計算規則の照合

`ruby tools/module_replay.rb Init.Prelude --negative` は129個の再帰子から
159個の計算規則を読み出す。RULES 行は比較が通った再帰子と規則の件数を示す。
規則は宣言ごとの nodes に格納し、[Signature](../tools/signature.rb) が
コンストラクタの順序、フィールド数、右辺を比較する。
[負例](../test/signature_test.rb) では順序の反転、規則の欠落、右辺の改変を試す。

## 宣言と依存先だけを再検査する

~~~sh
ruby tools/module_replay.rb Init.Data.Array.Lemmas --only=Array.foldlM_toList.aux._unary
ruby tools/module_replay.rb Init.Data.Array.Lemmas --steps=2000000 --only=_private.Init.Data.Array.Lemmas.0.Array.toList_reverse.go._unary
~~~

--only は複数回指定できる。指定した宣言とその依存先を空の環境から検査し、
結果を selected.json に保存する。全件の replay.json とは別の記録である。
--steps は宣言ごとの Ruby 側の計算量上限で、既定値は 150,000。
公式カーネルのハートビートと単位は一致しない。上限を上げた試験は、
証明そのものの検査に通るかと、既定の計算量で終了するかを分けて調べるために使う。

## 宇宙レベルの比較

ruby tools/level_probe.rb は [Levels.lean](../tools/Levels.lean) の413項目を順序付きで
組み合わせ、170,569組について次の二つを照合する。重複する式を含むため、異なる正規形の個数とは異なる。
基本の14項目に、各ペアから作った max と imax、個別に選んだ7項目を加える。
同名のパラメータとメタ変数も含む。

- Sort a と Sort b の等価性を Kernel.isDefEq で確認する。
- Box (A : Sort a) : Sort b と、A の値を一つ受け取るコンストラクタを空の環境に登録する。
  Lean の Kernel.Environment.addDeclCore と Ruby の inductive の受理・拒否を比較する。

二つ目には、フィールドの宇宙の上限に加えて、Box の宇宙引数を具体化した後の型検査も含まれる。

## 末尾が未知の文字リストの UTF-8 符号化

ruby tools/utf8_probe.rb は [Lean 側](../tools/Utf8.lean) と Ruby 側に
同じ局所変数 xs : List Char を導入する。13種類の符号位置を Char.ofNat に渡し、
その文字を xs の前に追加する。文字列の外側のコンストラクタ、先頭のバイト列、
残りの列と xs の符号化との定義的等価性を比較する。ruby tools/upstream.rb にも含まれる。

### 商型登録の計算予算

`ruby tools/quotient_probe.rb` の QLIMIT は、商型と直後の公理の登録結果を
Lean と Ruby で照合する。中断要求の有無を変えた二例の読み方は [発展編の第147節](advanced.md#147-商型を登録した直後にもう一つ公理を追加できるか) を参照。

### 自然数演算の定義がない場合

`ruby tools/bare_nat_probe.rb` で、空の環境の 15 演算について宇宙引数なしと
余分な引数ありの 30 例を比較する。さらに公理だけの環境で加算の簡約 2 例と
定義的等価性 1 例を調べる。発展編第149節で判定の流れを図解した。

第186節の `CLAIM` 4例は `Checker.new` の既定値で定理を登録し、公式版の受理結果と
例外の種類を照合する。第185節の再帰子3例、第187節の `ADDREC` 4例と合わせて44例になる。

`ADDREC` は Lean の空の環境に教材と同じ `Nat.rec` による定義を登録する。
部分適用と、右引数が 0、2、変数のときの弱頭正規形を調べる。
Ruby だけで二つの入口を比較するには `ruby test/nat_reduction_test.rb` を使う。

第188節の η 展開は `ruby test/nat_reduction_test.rb -n /eta_expansion/` で確認する。
両方向の比較、未知の右引数での簡約、二つの定理登録 API、引数を入れ替えた反例を調べる。
`ruby tools/upstream.rb` では公式の `etaFirst.lean` から取り出した `tst2` から
`tst10` の証明項を Ruby で再検査する。

| 証明の型 | 宣言した型 | 判定 |
|---|---|---|
| `P (Nat.add x 0)` | `P x` | 型不一致 |
| `P (Nat.add x 2)` | `P (Nat.succ (Nat.succ x))` | 型不一致 |
| `P (Nat.add 6 2)` | `P 8` | 受理 |
| `P (Nat.add 6 2)` | `P 9` | 型不一致 |

### 等価性判定の順序

`ruby tools/def_eq_probe.rb` の DEFEQ 行では、通常の比較結果と例外を false に変える比較結果を並べる。
bool で始まる 5 例を空の環境と通常の環境で実行する。
`ruby -r./tools/nat_size_probe -e "NatSizeProbe.compare"` の ARITY 行では、
部分適用と完全適用を左右両方向に比較し、上限 8、16 バイトでそれぞれ例外の種類と本文を照合する。
二つの判定手順は発展編第150節を参照。

`ruby tools/def_eq_probe.rb` の `MAJOR index.*` と `MAJOR parameter` は、
K 規則が未解決変数の位置によって変わる9例を照合する。発展編第107節を参照。
`stuck` は入力の式がそのまま返った場合で、例外の `error` と区別している。
Ruby 単独の確認には `ruby test/conversion_test.rb` を使う。

### 関数の引数型を比較する（発展編第170節）

`ruby tools/upstream.rb` の DOMEQ 行は、引数型の入れ子を 14、15、16、30、31、32、1,024 段とし、
各段数で深さ上限 1、2、256 を指定して公式版と照合する。
`ruby test/resource_test.rb -n /deep_domain_equality/` では、最も内側の戻り値だけが
異なる場合も調べる。こちらは Ruby 単独で実行できる。

注釈を挟む場合は同じ公式比較の TAGEQ 行を参照。引数型と本体の2か所を別々に試し、
段数7通りと上限3通りを組み合わせる。Ruby 側だけを実行するには
`ruby test/resource_test.rb -n /metadata_between_binders/` を使う。

### 関数適用の比較（発展編第172節）

`ruby tools/upstream.rb` の APPEQ 行では、`probeMap : Nat → Nat` を
8、12、14、16、30、512、1,024回適用し、深さ上限1、2、256で照合する。
各式を型族 `ProbeAt` の添字に使い、宣言の引数型とラムダ式の引数型で
出発点だけを `0` と `Nat.zero` に変えて定義的等価性の検査を起こす。

TAGAPP 行では同じ21通りについて、各適用の引数を `Expr.mdata` で包む。
上限256で1,024段を受理するか、上限2では同じ入力を深さ超過として扱うかを確認する。
第173節の不一致例は `ruby test/resource_test.rb -n /alternating_metadata/` と
`ruby test/delta_test.rb -n /metadata_on_projection/` で再現できる。

### 帰納型の診断順序（発展編第174節）

`ruby tools/parameter_probe.rb` の `PARAM priority` は宇宙名を二つとも `u` に固定し、
空の宣言、引数不足、注釈で隠れた Π、正しい引数、未知の定数、過大な引数個数、
予約名の7例で最初のエラーの種類と本文を照合する。
Ruby 単独では `ruby test/parameter_test.rb -n /common_parameters_are_extracted/` を実行する。

`PARAM early` の6例ではコンストラクタの共通引数不足や局所変数の持ち出しと、
宇宙名の重複、未知の定数、登録済みの型名を組み合わせて最初の診断を比較する。
Ruby 単独では `ruby test/parameter_test.rb -n /constructor_shape_and_nested_capture/` を実行する。

### 相互帰納型の仮登録と例外（発展編第175節）

`ruby tools/parameter_probe.rb` の `PARAM snapshot` では、未知の定数、構成子の重複、
一つ目と二つ目の再帰子の名前衝突を試す。各行の末尾6列は順に
`SnapA`、`SnapB`、`SnapA.mk`、`SnapB.mk`、`SnapA.rec`、`SnapB.rec` の種類。
`-` は例外の環境に未登録であることを示す。元の環境に6件が残らないことも両言語で確認する。

### 入れ子の探索順と名前の衝突（発展編第176節）

`ruby tools/parameter_probe.rb` の `PARAM queue` では、補助型・動機・分岐の個数と、
各補助再帰子の計算規則に現れる構成子名の順序を比較する。`PARAM occupied` は同じ4例で
`QueueTree.rec_2` を先に公理として登録し、受理または衝突した名前と例外内の
`QueueTree.rec_1` の有無を照合する。`PARAM nestedError` は共通引数に
構成子の局所変数を持ち出した場合のエラー本文を照合する。

### 添字付きの箱を経由する再帰（発展編第177節）

`ruby tools/parameter_probe.rb` の `PARAM indexBox` で、通常の Π、別名、β 簡約、
注釈、let、結果の Sort に β 簡約が必要な場合を比較する。
`1 2 3 true true` は順に、添字1個、動機2個、分岐3個、推論した型が Nat と定義的に等しい、
弱頭簡約で自然数7になることを表す。`mismatch` 行は、木と箱の宇宙が異なる場合の拒否理由。
Ruby だけで確認するには `ruby test/parameter_test.rb -n /nested_index_and_result/` を実行する。

### 帰納法の仮定名と引数注釈（発展編第76節・第183節）

`ruby tools/parameter_probe.rb` の `PARAM ih` は26通りの名前を使って再帰子を生成する。
比較用スクリプトは `Export.lean` と `Parameters.lean` を結合し、モジュール出力と同じ方法で
名前を記録する。マクロのスコープ、点や引用符を含む名前、数値と数字の文字列を含む。
各行の末尾の `true false true` は、元の引数が暗黙、帰納法の仮定が明示、
元の引数の型が注釈を外した `NameTree` に一致することを表す。
Ruby 単独では `ruby test/parameter_test.rb -n /hypotheses_keep_name_components/` を実行する。

### 無名の型とマクロスコープ付きの型（発展編第184節）

`ruby tools/parameter_probe.rb` の `PARAM root` では、通常の登録、入れ子、
コンストラクタ名の衝突2例、既存の公理との衝突、引用された名前を照合する。
成功行の末尾は補助再帰子 `rec_1` の有無、重複行の末尾は例外の環境に無名の型が
あるかを示す。`PARAM scoped` では型名、再帰子名、分岐名を照合する。
`ruby test/parameter_test.rb -n /family/` は Ruby だけで再帰子の適用まで確認する。

### 深く入れ子になった通常の定義（発展編第73節）

`ruby tools/regular_probe.rb` は [Regular.lean](../tools/Regular.lean) の
`Kernel.isDefEq` と Ruby の `kernel_is_def_eq?` を照合する。
引数を返す関数と無視する関数をそれぞれ16、256、512、1,024回重ねる。
最も内側を `0` と `Nat.zero` にした組、`0` と `1` にした組の合計16例を調べる。
深さ制限と中断の確認には `ruby test/delta_test.rb -n /nested_regular/` を使う。

### 射影の比較と計算予算

[射影の図解](advanced.md#178-射影を比べたあと何を覚えておくか) の例は
`ruby test/resource_test.rb` で再現できる。公式版との照合には `ruby tools/upstream.rb` を使う。

| ケース | 戻り値の比較 | 宣言が通る最小予算 |
|---|---|---:|
| pairRepeat | 二番目の射影を通して別名と本名を比較 | 60 |
| pairMixed | 二番目の射影から両方とも Nat が得られる | 55 |
| fieldThenDirect | 別名と本名を直接比較 | 43 |

### 単元型と別名

[フィールドがない値の比較](advanced.md#179-フィールドがない値をどう比べるか) も
`ruby test/resource_test.rb` と `ruby tools/upstream.rb` で調べる。
`unitA` は本名、`unitB` と `unitC` は別名で型を宣言した公理。
各行の二つの値は、宣言した型とラムダ式の引数型にそれぞれ現れる。

| ケース | 宣言側 | ラムダ側 | 宣言が通る最小予算 |
|---|---|---|---:|
| unitForward | unitA | unitB | 50 |
| unitReverse | unitB | unitA | 49 |
| unitSame | unitA | unitA | 22 |
| unitBothAliases | unitB | unitC | 55 |

### 深い射影の比較

`ruby tools/regular_probe.rb` は関数適用16例に加え、[射影を重ねた例](advanced.md#180-射影を4096段重ねると何が積み上がるか)
を16、1,024、2,048、4,096段で公式版と照合する。`PROJ` の4行がすべて `true` になる。
`ruby test/delta_test.rb -n /nested_projections/` は同じ検査器で深さ制限、
途中での中断、制限を外した再試行を順番に確かめる。

### 宇宙レベルの名前の順序

`ruby tools/level_probe.rb` は [名前の比較](advanced.md#181-宇宙レベルの名前はどちらが先か)
を宇宙パラメータとメタ変数で各625組調べる。[Lean 側](../tools/Levels.lean) で
`max a b` が正規化後もそのままなら1、並べ替えや重複除去で変われば0と記録する。
この `NAMEORDER` は Lean の `Level.normalize` と Ruby の `name_order_key` を照合する。
`KERNELORDER` は同じ各625組について、両辺に succ を付けた max と imax の
Sort を両カーネルの等価性判定に直接渡す。さらに `ORDERDECL` で
4件の定義を登録し、受理と型不一致を照合する。
短い回帰テストは `ruby test/diagnostic_test.rb -n /universe_name_order/` で実行できる。

`ruby tools/level_probe.rb` は [表示が同じ名前](advanced.md#182-同じ表示の二つの公理を区別する)
も検査する。`COLLISION distinct constants and parameters` は、両カーネルが二つの公理を
異なる定数と判定し、Ruby が二つの宇宙パラメータの参照を保持したことを示す。

### 再帰子の主引数がリテラルの場合（発展編第185節）

`ruby tools/utf8_probe.rb` の `STRREC` は、主引数をリテラル、公理の適用、
コンストラクタに変えて比較する。二つの真偽値は元の式が残ったか、7 になったかを表す。
`STRDEF` は標準の定義がある場合を空文字列、英字、`茶🍵` で照合する。
Ruby 単独なら `ruby test/utf8_test.rb -n /literal_conversion/` で試せる。

`ruby tools/bare_nat_probe.rb` は自然数でも同じ分岐を調べる。実験用の環境で
`Nat.unit` を唯一のコンストラクタ、`Nat.zero` を公理として登録する。
`Nat.rec` の主引数が数値リテラルの 0 なら簡約が止まり、定数 `Nat.zero` と
コンストラクタ `Nat.unit` では 7 になる。いずれも型検査を通してから比較する。
