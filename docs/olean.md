# Ruby で作った宣言を Lean で使う

Lean 4.37.1 と Ruby が入った環境で、リポジトリのルートから試せる。
宣言を一つの通常の `.olean` にまとめる方法と、依存先を別ファイルに残す方法を紹介する。
ファイル形式の読み書きには公式ランタイムを使う。

式中の匿名名、リテラル `_`、構造化 binder name の往復は[束縛名の OLean 往復](olean_binder_names.md)にまとめた。

## 小さな環境を保存する

次のコードを `save.rb` として保存し、`ruby save.rb` を実行する。
同名のファイルがある場合は保存に成功したときだけ置き換える。

```ruby
require_relative "tools/olean"
include MiniLean::Terms

env = MiniLean::Checker.new
a = env.declare("Sample.A", sort(1))
x = env.declare("Sample.x", a)
env.declare("Sample.copy", a, x)

MiniLean::Olean.write(env, "Sample.olean", module_name: "Sample")
restored = MiniLean::Olean.read("Sample.olean")
p restored.kernel_whnf(const("Sample.copy"))  # ["const", "Sample.x", []]
```

`Sample.copy` は定義なので、本体の `Sample.x` まで簡約できる。
`Sample.x` は公理なので、ここで止まる。

同じディレクトリに `Consumer.lean` を作る。
冒頭の `prelude` は標準ライブラリの暗黙の読み込みを止める。

```lean
prelude
import Sample
#check Sample.copy
```

PowerShell では `$env:LEAN_PATH = (Get-Location).Path`、bash では
`export LEAN_PATH="$PWD"` を実行し、`lean Consumer.lean` を実行する。
出力は `Sample.copy : Sample.A` になる。

## 公式の自然数を使って一つだけ定義を追加する

次の例では `Init.Prelude` の宣言を Ruby で再検査する。
保存するのは追加した定義と、その定義が依存するモジュールの名前だ。

```ruby
require_relative "tools/olean"
include MiniLean::Terms

roots = ["Init.Prelude"]
base = MiniLean::Olean.import_modules(roots)
child = base.add_decl_core(:definition, name: "sumFromRuby", type: const("Nat"),
                           value: app(const("Nat.add"), nat(10), nat(12)))
MiniLean::Olean.write(child, "Arithmetic.olean", module_name: "Arithmetic", imports: roots)
copy = MiniLean::Olean.read("Arithmetic.olean")
p copy.module_name_for("Nat")          # "Init.Prelude"
p copy.module_name_for("sumFromRuby")  # "Arithmetic"
p copy.kernel_whnf(const("sumFromRuby"))  # ["nat", 22]
```

同じ検索パスを使えば、Lean からもこの計算を確かめられる。

```lean
prelude
import Arithmetic
theorem sumCorrect : Eq sumFromRuby 22 := Eq.refl 22
```

`imports:` を省くと、読み込んだ宣言も含めて一つのファイルにまとめる。
指定した場合は、読み込み元を持つ定数を保存対象から除き、
新しいモジュールから元のモジュールをすべてたどれることを確認する。
同じ名前のファイルの内容が途中で変わらないように、実験中は依存先を固定する。

## 二つの経路で同じモジュールを読み込む

矢印は import する側から依存先を指す。

```mermaid
flowchart TD
  T["Top で topCopy を定義"] --> D["Derived で derived を定義"]
  T --> S["Side で sideCopy を定義"]
  D --> E["External で ExternalX を宣言"]
  S --> E
```

`MiniLean::Olean.import_modules(%w[Derived Side], search_paths: [dir1, dir2])`
は Lean のローダーが返した順に External、Derived、Side を読む。
External の読み込みは一回で済む。Ruby は出所をモジュール番号で記録し、
各宣言を検査する段階で必要な式だけを一時ファイルから取り出す。
Top の保存時に Side だけを指定すると、Derived をたどれないため拒否する。

ファイルを指定する `read` と `write` は、そのファイルのディレクトリ、
`search_paths:`、既存の `LEAN_PATH` の順で検索先を子プロセスに渡す。
`read("Example/Part.olean", module_name: "Example.Part", search_paths: ["."])`
のように、階層を持つ場合は完全なモジュール名と検索の起点を渡す。

## 日本語の名前と、ファイル名に含まれるドット

Lean のモジュール名は、ファイルへの経路を表す文字列の列です。
たとえば `«教材».«第1.章»` では、引用の外のドットだけが階層の区切りです。
下の図では、二つの入力が異なるファイルを指します。

```mermaid
flowchart LR
  A["«教材».«第1.章»"] --> B["2 成分　教材 / 第1.章"]
  B --> C["教材/第1.章.olean"]
  D["«教材».«第1».«章»"] --> E["3 成分　教材 / 第1 / 章"]
  E --> F["教材/第1/章.olean"]
```

Ruby 側で試すにはリポジトリの直下で次のコードを実行します。

```ruby
require_relative "tools/olean"

p MiniLean::Olean.module_parts("«教材».«第1.章»") # ["教材", "第1.章"]
p MiniLean::Olean.module_parts("«007»")           # ["007"]
p MiniLean::Olean.module_parts("007")             # ["007"]
```

宣言名には数値の成分もありますが、ファイル名の `007` は文字列です。
整数にすると先頭のゼロが消え、別のファイルを探すことになります。
[Ruby の読み書き処理](../tools/olean.rb) は引用を解いて文字列の配列を作り、
[Lean 側の nameOf](../tools/Olean.lean) は各成分を順に `Name.str` でつなぎます。
所属先の照会では、Lean の出力に合わせて `«007»` と表示されます。

モジュール名の入力は Ruby 側で UTF-8 にそろえてから JSON に書き出します。
Lean との間でコードページ依存のバイト列を渡さないため、日本語名も同じ成分として扱えます。
ファイルパスは Ruby の通常のパス文字列として渡すので、Windows でも実際のファイル名と
`module_name:` の成分を別々に指定できます。

`read("A.B.olean")` はファイル名から 1 成分の `«A.B»` を推定します。
階層がある `A/B.olean` は `module_name: "A.B"` と指定します。
引用内でもパス区切り、制御文字、予約デバイス名などは使えません。
検索先のディレクトリは `search_paths:` に指定します。

[往復試験](../tools/module_name_probe.rb) は、Lean で `«教材».«第1.章»` を作成し、
Ruby で直接開いてから新しい公理を追加し、`«007»` に保存します。先頭ゼロを保って
直接開くことも照合します。さらに Lean で
`public import «007»` を含むモジュールをコンパイルし、Ruby で定義を簡約します。

```sh
ruby tools/module_name_probe.rb
```

## 宇宙パラメータ名を保って往復する

宣言の宇宙パラメータは位置で使われるため、`u` と `v` に名前を変えても型の
alpha-equivalence は変わりません。一方、`.olean` に記録された名前は再出力時にも保ち、
`compare_metadata: true` では同じ個数だけでなく名前の列も照合します。

```mermaid
flowchart LR
  L["Lean 宣言: Poly.{custom}"] --> J["JSON 行: levels [custom]"]
  J --> R["Ruby replay: [:custom]"]
  R --> O["公式 Lean が .olean を保存"]
  O --> B["Ruby read が [:custom] を復元"]
  R -. "意味の比較は alpha-equivalence" .-> A["同じ型として扱う"]
  B --> C["metadata 比較は名前列を完全照合"]
  C -->|"custom → changed"| X["同数でも不一致"]
```

名前の保存は監査用の metadata 比較です。宇宙パラメータ名が異なる宣言を型検査で
不一致にするものではありません。OLean round-trip の回帰テストは公式 Lean の保存・読込を
通し、`custom` が Ruby 側でも同じ名前で残ることを確かめます。公式比較の
[`Parameters.lean`](../tools/Parameters.lean) は単独・相互 recursor の両方で、利用者が
`u, u_1` を使うと motive 用の fresh 名が `u_2` になり、level 列 `u_2, u, u_1` が
Lean と Ruby で一致することも検査します。

既存の公式 export 全体を再 replay せずに recursor の名前列を監査するには、
`modules.jsonl` のパスを CLI に渡します。ファイルを逐次読み取り、inductive と recursor
行だけを選んで、全 recursor の公式 level 列を Ruby の fresh 名規則と照合します。
同じディレクトリの `.header` にある digest と `EXPORTED` 件数も検査するため、空の export、
別形式の export、header にないモジュールの行、途中で recursor 行が欠けたファイルは失敗します。recursor の型 DAG も追い、
型で使われているのに level 宣言から欠けた fresh 名を検出します。

```powershell
ruby tools/recursor_level_audit.rb ..\init-2860167\tmp\Init\modules.jsonl
```

```mermaid
flowchart LR
  F["公式 export: family level 列"] --> R["Ruby fresh_output_level"]
  F --> O["公式 export: recursor level 列"]
  R --> E["fresh name + family levels"]
  O --> C["完全一致を比較"]
  E --> C
  C -->|"一致"| P["exact metadata を確認"]
  C -->|"同数でも名前違い"| X["監査失敗"]
```

Init 全体の既存 export では 614 family と 616 recursor を調べ、fresh 名の衝突回避が
必要な 293 件を含めて不一致はありませんでした。CLI の負例テストは同じ個数のまま
fresh 名を変えた行、宣言から fresh 名だけを落とした行、family parameter の順序を変えた行、
header にない module source の行をそれぞれ拒否します。digest と件数は export 作成後の欠落を
見つけますが、file と header を同時に書き換えた入力の出所や Lean 環境の真正性までは証明しません。

## 依存先ごとに公開範囲を決める

分割モジュールの `imports:` と `import_modules` には、モジュール名のほかに
`[名前, public, all, meta]` という配列も渡せる。最後の三つは真偽値で指定する。

| Lean の指定 | Ruby の指定 | 読み込み側での意味 |
|---|---|---|
| `import Parts` | `["Parts", false, false, false]` | 公開された宣言を内部で使う |
| `import all Parts` | `["Parts", false, true, false]` | 内部用の宣言も使う |
| `public import Side` | `["Side", true, false, false]` | 公開された宣言を再公開する |
| `public meta import Side` | `["Side", true, false, true]` | 再公開し、実行用の中間表現も要求する |

従来の文字列指定 `"Side"` は `public import Side` と同じ扱いになる。
モジュールシステムの規則を使うには `import_modules` で `view: :exported`
または `:server` を選ぶ。既定の `:private` では Lean の通常ファイルと同様、
内部の再検査用に推移的な依存先をすべて読み込む。

~~~mermaid
flowchart LR
  P["Parts の非公開名 secretX"] -->|import all| F["Facade 内で使える"]
  S["Side の公開名 SideType"] -->|public meta import| F
  F -->|import Facade| C["SideType が見える"]
  F -->|import all Facade| D["SideType と secretX が見える"]
~~~

図の実験は [check_import_edges](../tools/split_module_probe.rb) にある。
次の抜粋では Parts と Side を作成済みとする。

~~~ruby
roots = [["Parts", false, true, false], ["Side", true, false, true]]
base = MiniLean::Olean.import_modules(roots, view: :exported, search_paths: [dir])
base.declare("localCopy", const("ExternalA"), const("secretX"))
path = File.join(dir, "Facade.olean")
MiniLean::Olean.write(base, path, module_name: "Facade", imports: roots, exports: {})
api = MiniLean::Olean.read(path, view: :exported)
p api.module_imports.fetch("Facade")  # roots と同じ順序・属性
p api.constant_names                  # ["SideType"]
~~~

`module_imports` は各ファイルに記録された直接の依存関係を保持する。
公開側で読み込まない Parts も Facade の記録には残る。
公開する本体の検査には再公開できる名前だけを使うので、
この例の localCopy を `:full` に変更すると保存は失敗する。

## 本体を隠して型だけを公開する

`copyX : ExternalA` の本体が非公開の `secretX` である例を試す。
公開する名前と公開方法を `exports:` に渡すと、三つのファイルができる。

```ruby
require_relative "tools/olean"
include MiniLean::Terms

env = MiniLean::Checker.new
type = env.declare("ExternalA", sort(1))
secret = env.declare("secretX", type)
env.declare("copyX", type, secret)
MiniLean::Olean.write(env, "Parts.olean", module_name: "Parts",
                     exports: { "ExternalA" => :full, "copyX" => :axiom })

pub = MiniLean::Olean.read("Parts.olean", view: :exported)
all = MiniLean::Olean.read("Parts.olean", view: :private)
p pub.find_constant("secretX")                 # nil
p pub.constant_info("copyX").kind              # :axiom
p all.constant_info("copyX").kind              # :definition
p all.find_exported_constant("copyX").kind     # :axiom
p all.kernel_whnf(const("copyX"))              # ["const", "secretX", []]
```

| 読み込み指定 | 順番に開くファイル | この例で見える宣言 |
|---|---|---|
| `:exported` | `Parts.olean` | ExternalA と copyX の型 |
| `:server` | さらに `Parts.olean.server` | 公開側と同じ2宣言 |
| `:private`（既定） | さらに `Parts.olean.private` | secretX を含む3宣言と copyX の本体 |

```mermaid
flowchart TD
  A["Ruby で作った宣言"] --> B["全宣言を公式カーネルで検査"]
  A --> C["exports で選択し、型だけ公開する定義を公理に変換"]
  C --> D["公開側の宣言だけで型検査"]
  D -->|非公開名が必要| E["保存を中止"]
  D -->|成功| F["saveModuleDataParts"]
  B -->|成功| F
  F --> G[".olean"]
  G --> H[".olean.server"]
  H --> I[".olean.private"]
```

`:full` は本体も公開する。例の copyX を `:full` に変えると、
公開側で secretX が見つからず保存に失敗する。`:axiom` は安全な定義、
定理、不透明定数に使える。指定から外した宣言は非公開になる。
帰納型と相互宣言はブロックの先頭名を指定する。
`exports: {}` は全件非公開、`exports:` の省略は通常の単一ファイルを意味する。

三つのファイルは先に保存した部分を参照するので、必ず同じ組を使う。
公開範囲はデータの暗号化やアクセス制御を意味しない。内部用ファイルまで
渡せば、Lean の `import all Parts` で非公開名も参照できる。
Ruby でいう非公開は公開表から名前を除外する処理で、Lean のエラボレータが
生成する `_private` 接頭辞は自動で付けない。

[分割モジュールの試験](../tools/split_module_probe.rb) は
`ruby tools/split_module_probe.rb` で実行できる。
公式の `lean -o` と Ruby が作ったファイルをそれぞれ三段階で開き、
さらに Lean の `import` と `import all` で名前の見え方を確かめる。

## 宣言が通る二つの検査

```mermaid
flowchart TD
  A["Ruby の Checker"] --> B["参照先を先に並べる"]
  B --> C["宣言ごとに式の表を作る"]
  C --> D["Lean の addDeclCore で再検査"]
  D -->|失敗| E["一時ファイルを破棄"]
  D -->|成功| F["writeModule で .olean を保存"]
  F --> G["別の Lean プロセスで import"]
  F --> H["readModuleData で定数を列挙"]
  H --> I["Ruby の ModuleReplay で空の環境から再検査"]
  I --> J["復元した Checker"]
```

[Declarations](../tools/olean.rb) は定数名を宣言単位にまとめ、
Ruby 標準ライブラリの TSort で依存順に並べる。たとえば
`Box.mk` を使う定義は、構成子を生成する `Box` の後に置く。
相互帰納型は一つの宣言として扱う。商型の四つの定数は
`Eq` を登録してから一度に生成する。

同じ式を二回使う `f x x` では、式の表に x を一度だけ置く。
[Lean 側](../tools/Olean.lean) は子の番号から親の式を組み立てる。
名前も成分ごとに渡すので、数値の `Sample.3`、文字列の
`Sample.«3»`、ドットを含む `Sample.«x.y»` は区別できる。

保存時には Lean が再帰子を生成する。復元時には
[ModuleReplay](../tools/module_replay.rb) が Ruby で再び生成し、
保存された型と計算規則を照合する。証明を持つ定理は証明も再検査する。
公理は公理として残る。

## 同じ名前の定理を二つ読み込む

次の例では、二つのモジュールがそれぞれ `shared` という定理を持ちます。
両方とも共通のモジュールから `Holds : Prop → Prop` を読み込んでいます。

```lean
-- Visible.lean
public theorem shared (P : Prop) (h : Holds P) : Holds P := h

-- LocalProof.lean
public theorem shared {Q : Prop} (q : Holds Q) : Holds Q := q
```

引数名と暗黙指定を除けば型は同じです。次のように読み込むと、
`LocalProof` の本体を内部で使えます。読み手に公開するのは `Visible` から来た宣言だけです。

```lean
module
prelude
public import Visible
import all LocalProof
```

```mermaid
flowchart LR
  V["Visible　明示引数 P"] --> I["内部の候補を比較"]
  L["LocalProof　暗黙引数 Q"] --> I
  I --> T["内部は Q の定理と証明"]
  V -->|public import| E["公開の候補を比較"]
  L -->|import all| N["公開の候補から外す"]
  E --> A["公開は P の型だけ"]
  V -->|先に読み込んだ宣言| O["所属先は Visible"]
```

Ruby で確認するときは三つの問い合わせを使い分けます。

| 問い合わせ | この例の結果 |
|---|---|
| `env.module_name_for("shared")` | 最初に宣言した `Visible` |
| `env.find_constant("shared")` | 引数が `{Q : Prop}` の定理。証明あり |
| `env.find_exported_constant("shared")` | 引数が `(P : Prop)` の公理。証明なし |

[読み込み処理](../tools/olean.rb) は各モジュールに至る公開経路を確認します。
名前だけを照合すると、非公開の候補まで公開してしまいます。
[候補の選択](../tools/import_conflicts.rb) では、まず宣言が共存できるか検査します。
次に公開経路に残った候補のうち、証明付きの定理を優先し、同じ種類なら後の候補を採用します。
公開用に選んだ公理に、内部で使う証明を付け足すことはありません。

[比較試験](../tools/import_conflicts_probe.rb) は必要なモジュールを一時ディレクトリに作ります。
リポジトリの直下で `ruby tools/import_conflicts_probe.rb` を実行すると、
直接読み込む場合と別のモジュールを通して読み込む場合を確認できます。

## 空のファイルを一つ読むと何が変わるか

`prelude` とだけ書いた `Bare.lean` をコンパイルすると、宣言も依存先もない
`Bare.olean` ができます。次の二つの環境はどちらも宣言が 0 件です。

```ruby
require_relative "tools/olean"

empty = MiniLean::Olean.import_modules([])
bare = MiniLean::Olean.read("Bare.olean")
p [empty.quotient_initialized?, empty.contains_constant?("Quot")] # [false, false]
p [bare.quotient_initialized?, bare.contains_constant?("Quot")]   # [true, false]
```

Lean 4.37.1 は直接 import があれば、通常は標準ライブラリが商型を初期化していると仮定します。
ファイルを直接開く場合、読み込んだファイル自身がその 1 件です。
この違いを再現するには、次の順序が重要です。

```mermaid
flowchart TD
  A["空の環境から宣言を再検査"] --> B{"商型の宣言があるか"}
  B -->|ある| C["Eq の形を検査し、Quot など 4 定数を登録"]
  B -->|ない| D["宣言表に商型を追加しない"]
  C --> E["再検査がすべて成功"]
  D --> E
  E --> F["直接 import の有無で quotInit を設定"]
  F --> G["拡張の記録を復元"]
```

先にフラグを立てると、実際に商型の宣言がある場合にも登録済みと判断して
4 定数の登録を飛ばしてしまいます。逆に、宣言表だけを見ると空のファイルの例を説明できません。

[比較試験](../tools/quot_import_probe.rb) は `ruby tools/quot_import_probe.rb` で実行できます。
宣言のない環境であえて `Quot.lift` の式を作り、型検査と弱頭簡約を別々に呼びます。
空のファイルを読み込むと簡約は代表元の 7 を返しますが、型検査は未宣言の定数を拒否します。
この結果から、**簡約に成功しただけでは型の正しさを保証できない**ことが分かります。

## 補助名の所属先と宣言の有無

関数が引数を使わない場合、Lean のコンパイラは不要な引数を省いた関数を生成することがあります。
次の例では `choose` が第 2 引数を使いません。

```lean
module
prelude
public section
inductive Token where
  | yes
  | no
def choose (x _y : Token) : Token := x
```

これを `Tokens.lean` として `lean -o Tokens.olean Tokens.lean` でコンパイルすると、
Lean 4.37.1 は `choose._redArg` という補助名を作ります。
所属モジュールを探すときと、型検査のために宣言を探すときで、参照する表が違います。

```mermaid
flowchart TD
  O["Tokens.olean と分割ファイル"] --> C["宣言表"]
  O -->|公開用| P["公開用の補助名"]
  I["Tokens.ir.sig と Tokens.ir"] -->|サーバー用・内部用| R["実行用の補助名"]
  P --> A["補助名の所属表"]
  R --> A
  C --> F["find_constant は宣言を返す"]
  C --> M["module_name_for は所属先を返す"]
  A --> M
```

```ruby
require_relative "tools/olean"

env = MiniLean::Olean.read("Tokens.olean")
p env.module_name_for("choose._redArg") # "Tokens"
p env.find_constant("choose._redArg")   # nil
pub = MiniLean::Olean.read("Tokens.olean", view: :exported)
p pub.module_name_for("choose._redArg") # nil
p pub.module_name_for("choose._boxed")  # "Tokens"
```

通常形式では本体ファイルに補助名が含まれます。分割形式の内部用とサーバー用では、
`.ir.sig` があれば対応する `.ir` も必要です。同じビルドで生成したファイルを一緒に置きます。
読み取るのは名前の情報で、Ruby 側で中間表現の命令を実行することはありません。

名前が重複したとき、`_boxed` や `_redArg` などの末尾を持つ名前は補助名の表を優先します。
一方、子モジュールを保存するときには [imported_declaration?](../lib/environment.rb) で
宣言自体が親から来たかを調べます。これにより、親の補助名と同名の宣言を子で追加しても
保存対象に残ります。

[比較試験](../tools/olean_origin_probe.rb) は上のモジュールを一時ディレクトリで作成し、
公式の `getModuleIdxFor?` と `find?` を使って両方の結果を確認します。

```sh
ruby tools/olean_origin_probe.rb
```

## 再現試験と範囲

`ruby tools/olean_probe.rb` は Lean が単独で作ったファイルの読み込み、
Ruby から保存した22宣言の読み戻し、Lean 側での二つの定理の検査、
不正な定義の保存拒否と既存ファイルの保全を確認する。
[試験のソース](../tools/olean_probe.rb) では各段階を個別に読める。

- 読み込みは信頼できる、同じバージョンとプラットフォームのファイルに限る。
  ネイティブ形式をランタイムで開いた後に Ruby の再検査が始まる。
- 外部 import も含めて信頼できる検索先だけを使う。`meta` に伴う
  中間表現の読み込みは Lean のローダーが担う。Ruby はそのコードを実行しない。
- 分割保存ではサーバー用の宣言は公開用と同じ。エディタ用の追加情報は生成しない。
  ファイルの置換は一つずつ行うため、保存中の同時読み込みは避ける。
  分割済みのファイルを単一ファイルに変更する場合は別の出力先を使う。
- [永続拡張](persistent_extensions.md) 以外の拡張状態、実行用 IR、
  診断カウンタは保存しない。補助的な Ruby の状態も引き継がない。
- Ruby で組み立てた無名の束縛には表示名 `_` を使う。
  相互再帰する定義にはメンバー全員を `all` に指定する。
