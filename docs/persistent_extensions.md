# 宣言に付けたメモを別のモジュールで読む

型検査に成功した宣言に、教材の章番号を付けたいとします。章番号は宣言の型に影響しません。
このような追加情報を環境に持たせるのが環境拡張です。ここでは Ruby の Hash を
Lean の `PersistentEnvExtension` に渡し、別のプロセスで取り出します。

## 環境を分岐する

リポジトリの直下から次の Ruby コードを実行します。Lean 4.37.1 を使います。

```ruby
require_relative "tools/olean"

notes = MiniLean::PersistentEnvExtension.new("Guide.Chapters")
base = MiniLean::Checker.new(extensions: [notes])
first = notes.add_entry(base, { "chapter" => 1 })
draft = notes.add_entry(first, { "chapter" => 2 }, visibility: :private)

p notes.entries(base)  # []
p notes.entries(first) # [{"chapter"=>1}]
p notes.entries(draft) # [{"chapter"=>1}, {"chapter"=>2}]

Dir.mktmpdir do |dir|
  path = MiniLean::Olean.write(draft, File.join(dir, "Guide.olean"),
                              module_name: "Guide", exports: {})
  reader = MiniLean::PersistentEnvExtension.new("Guide.Chapters")
  env = MiniLean::Olean.read(path, view: :exported, extensions: [reader])
  p reader.get_module_entries(env, "Guide") # [{"chapter"=>1}]
end
```

```mermaid
flowchart LR
  B["base 空"] --> F["first 第1章"]
  F --> D["draft 第1章と第2章"]
  F --> A["別の分岐にも第1章が残る"]
  D --> P["公開用 第1章"]
  D --> S["サーバー用 第1章"]
  D --> I["内部用 第1章と第2章"]
```

`add_entry` は追加後の環境を返します。配列や Hash の中身もコピーして凍結するため、
元の Hash を書き換えても保存内容は変わりません。同じ環境の中では拡張オブジェクトが鍵です。
ファイルを越えるときは登録名が鍵になるので、読み手は同名の拡張を新しく登録できます。

## 公開範囲を選ぶ

`exports: {}` は公開する宣言がゼロの分割モジュールを作ります。
拡張の各記録は宣言とは別に、次の表に従って振り分けます。

|追加時の visibility|公開用|サーバー用|内部用|
|---|---|---|---|
|exported（既定）|含む|含む|含む|
|server|含まない|含む|含む|
|private|含まない|含まない|含む|

**単一ファイルで保存すると全記録が入ります。** 公開用だけを配布するときは分割保存し、
`.server` と `.private` を配布対象から外します。公開範囲は暗号化やアクセス制御を提供しません。

## 親の記録を二度保存しない仕組み

```mermaid
flowchart TD
  N["Notes の記録 A, B"] --> M["imported の Notes 欄"]
  X["Child で C を追加"] --> L["local に C"]
  M --> E["entries は A, B, C"]
  L --> E
  L --> W["Child.olean に C と Notes への参照を保存"]
  W --> R["再読込後の imported"]
  N --> R
```

`imports: ["Notes"]` を指定すると、子は自分が追加した C だけを書き出します。
読み込み時には親と子が別々のキーに入ります。`get_module_entries` は読み込んだモジュール別に、
`entries` は読み込んだ分と手元で追加した分を合わせて返します。
依存先を指定せず一つにまとめて保存した場合は、親の分も新しいモジュールの記録になります。

## 登録済み拡張の初期化とインポート

Lean の永続拡張はプロセス内で登録され、登録時の `mkInitial` が初期状態を作り、
`addImportedFn` が依存モジュールごとの公開記録を受け取り、`addEntryFn` がローカル記録を
状態へ反映します。Ruby では同じ役割を `CustomPersistentExtension` の callback と
`Olean.register_extension` で明示登録します。登録済み拡張は `Olean.read` / `import_modules`
で `extensions:` を省略したときに復元されます。`extensions: [...]` を明示した呼び出しは
そのリストだけを使います。

```ruby
name = "Guide.Chapters"
MiniLean::Olean.register_extension(name) do
  MiniLean::CustomPersistentExtension.new(name,
    initial_factory: -> { { chapters: [] } },
    add_imported: ->(modules) { { chapters: modules.flatten } },
    add_entry: ->(state, chapter) { { chapters: state.fetch(:chapters) + [chapter] } },
    export_entries: ->(_env, state) {
      rows = state.fetch(:chapters)
      { exported: rows, server: rows, private: rows }
    })
end

env = MiniLean::Olean.read("Guide.olean") # 登録済み callback で復元
```

```mermaid
flowchart LR
  R["プロセス内の登録名と factory"] --> I["initial_factory: 初期状態"]
  F[".olean の拡張記録"] --> D["JSON bridge がデータを読む"]
  I --> A["add_imported: モジュールごとの公開記録"]
  D --> A
  A --> S["復元された extension state"]
  S --> E["export_entries: exported / server / private"]
  S --> K["宣言の型検査とは独立"]
```

ファイルには記録データと登録名だけを保存します。Ruby callback はプロセス内で登録した
factory からのみ作られ、`.olean` 内の文字列を Ruby コードとして評価しません。登録された
factory は `Olean.read` ごとに拡張インスタンスを作るため、`initial_factory` はその復元用
インスタンスにつき一度呼ばれます。`add_imported` には、各依存モジュールの公開記録を
モジュールごとに並べた配列が渡ります。空の記録を持つモジュールも境界として渡されます。

Lean の `addImportedFn` は `ImportM` の中で実行されるため、モジュール記録に加えて
読み込み中の環境と `Options` を参照できます。Ruby callback は従来の一引数形式を保ちつつ、
`->(modules, env, options) { ... }` または `->(modules, env:, options:) { ... }` の形式で
両方を受け取ります。二引数形式は従来どおり環境を受け取ります。`modules` はモジュール
ごとの記録配列で、`options` は callback 中に変更できないスナップショットです。

`Olean.read` と `Olean.import_modules` は `options:` に Lean の option 名と値を受け取ります。
名前は `"trace.Meta"` のようなドット区切り文字列です。Bool、String、非負 Integer はそれぞれ
Bool、String、Nat として渡り、負の Integer は Int になります。正の Int、Name など型を明示する
場合は `["int", 5]`、`["name", "My.Option"]` のようなタグ付き pair を指定します。Name の
数値成分やドットを含む成分は `["name", ["Part.With.Dot", 2]]` として渡せます。
Syntax 値は `["syntax", tree]` で渡します。`tree` は `"missing"`、または `node`、`atom`、
`ident` の constructor 名をキーにした object です。node の `kind` と ident の `val` は Name
component 配列、ident の `rawVal` と `SourceInfo.original` の部分文字列は `str`、`startPos`、
`stopPos` を含みます。`SourceInfo` は `"none"`、`synthetic`、`original` のいずれも保持し、
ident の `preresolved` には namespace と decl (Name と fields) の候補を渡せます。
`Olean.round_trip_import_options` は Lean 4.37.1 の Options/`DataValue` codec を直接往復検査します。

```mermaid
flowchart LR
  M["依存モジュール別の entries"] --> C["add_imported(modules, env, options)"]
  E["読み込み中の Environment"] --> C
  O["Lean Options: DataValue / Syntax"] --> C
  C --> S["拡張 state"]
```

この橋渡しは既知の Ruby 拡張型を明示的に再構成する機能です。Lean の任意のネイティブ
`PersistentEnvExtension α β σ` について、未知の `α` を自動で decode したり、OLean から
拡張実装や callback を復元したりはしません。公式 Lean でも callback は Lean プロセスに
登録済みの拡張実装が担います。拡張状態は環境・コマンド側の付加情報で、カーネルが宣言の
型を検査するために読む定数・型・帰納型情報とは別です。この実装の差は拡張登録とデータ
復元の境界にあり、カーネルの型検査規則を変更するものではありません。

### 初期化・取り込み・出力状態の公式比較

`tools/persistent_extension_state_probe.rb` は、Lean 側で `PersistentEnvExtension Nat Nat
(Nat × Array Nat)` を登録し、合成した一つの親モジュール記録 `#[3, 5]` を
`addImportedFn` に渡します。その後 `7` を追加し、取り込み直後の状態、更新後の状態、
exported / server / private の出力を Ruby callback の同じ入力と直接比較します。
Ruby 単独テストでは Lean を起動せず固定結果を検査し、この専用probeは次のように実行します。

```powershell
ruby tools/persistent_extension_state_probe.rb
```

```mermaid
flowchart TD
  M["公式 Lean: 親記録 [3, 5]"] --> AI["addImportedFn: total 8, local []"]
  AI --> AE["addEntryFn: 7 を追加"]
  AE --> S["state (15, [7])"]
  S --> O["exported [15] / server [15] / private [7]"]
  M2["Ruby: 同じモジュール記録 [3, 5]"] --> AI2["add_imported: total 8, local []"]
  AI2 --> AE2["add_entry: 7 を追加"]
  AE2 --> S2["state {total: 15, local: [7]}"]
  S2 --> O2["同じ3つの出力配列"]
  O --> C["値を比較"]
  O2 --> C
```

この fixture は公式の拡張 callback と Ruby callback の状態遷移を比較します。現行
`.olean` bridge が運ぶ実データは固定登録の `MiniLean.RubyEntriesV1` の JSON 文字列記録です。
そのbridgeが任意のLean拡張を自動登録・deserializeすることまでを示す比較ではありません。

## 入力と保存形式を変える

Lean の `PersistentEnvExtension α β σ` には三つの型が登場します。
たとえば、入力 β は単語、状態 σ は文字数の集計表、保存する値 α は整数です。
Ruby では [CustomPersistentExtension](../lib/persistent_extension.rb) に三つの処理を渡します。

```ruby
require_relative "tools/olean"

counter = MiniLean::CustomPersistentExtension.new("Counter",
  initial: { total: 0, local: 0 },
  add_imported: ->(modules) { { total: modules.flatten.sum, local: 0 } },
  add_entry: ->(s, word) { { total: s[:total] + word.size, local: s[:local] + word.size } },
  export_entries: lambda do |_env, s|
    n = s[:local]
    { exported: [], server: [n], private: [n, 0] }
  end)

env = MiniLean::Checker.new(extensions: [counter])
parent = counter.add_entry(env, "lean")
p counter.get_state(parent) # {total: 4, local: 4}
p counter.get_state(env)    # {total: 0, local: 0}
```

例では内部用だけに検査用の 0 を追加し、サーバー用との違いを目で追えるようにしています。

```mermaid
flowchart LR
  A["親で lean を追加"] --> B["total 4 / local 4"]
  B -->|export_entries| C["内部用の記録 4, 0"]
  C -->|add_imported| D["子の初期状態 total 4 / local 0"]
  D -->|add_entry ruby| E["total 8 / local 4"]
  E -->|export_entries| F["子の記録 4, 0"]
```

子で合計の 8 を保存すると、孫が親と子を読むときに 4 + 8 = 12 と数えてしまいます。
そこで `local` だけを保存します。`add_imported` はモジュールごとに分かれた配列を受け取り、
記録のないモジュールにも空配列が一つ対応します。`set_state` で集計表を置き換えても、
`get_module_entries` で読める親の記録はそのままです。

この拡張では各範囲の出力を独立に指定します。読み込んだ範囲以外の集計は復元できません。
親の別の範囲も後で必要になる場合は、保存時に `imports` で親への参照を残してください。

## IR 用のモジュール記録

Lean 4.37.1 の `PersistentEnvExtension.getModuleIREntries` は、通常の
`getModuleEntries` が見る環境拡張状態とは別に保持された IR 用の imported entries を読みます。
IR の記録がない拡張や指定モジュールには空配列を返します。Ruby でもこの二つを混ぜず、
`restore` の `ir_modules:` に明示されたモジュール記録だけを
`get_module_ir_entries` で読めるようにします。

```ruby
env = notes.restore(base,
  { "Source" => [["Guide.Chapters", "private", "ordinary"]] },
  ir_modules: {
    "IRSource" => [["Guide.Chapters", "private", "ir-entry"]],
    "IRWithoutEntries" => []
  })

notes.get_module_entries(env, "Source")       # ["ordinary"]
notes.get_module_entries(env, "IRSource")     # []
notes.get_module_ir_entries(env, "IRSource")  # ["ir-entry"]
notes.get_module_ir_entries(env, "IRWithoutEntries") # []
notes.get_module_ir_entries(env, "NotLoaded") # []
```

```mermaid
flowchart LR
  N["restore の modules"] --> M["通常 entries"]
  I["restore の ir_modules"] --> R["独立した IR entries"]
  M --> G["get_module_entries"]
  R --> H["get_module_ir_entries"]
  S["state 更新"] -.-> M
  S -.-> R
```

両方の記録は拡張状態の別フィールドに保存するため、`set_state` や `modify_state` 後も保持されます。
`tools/Olean.lean` は公式 API `getModuleIREntries` から各 imported module の記録を取り出し、
`tools/olean.rb` はそれを `ir_modules:` に渡します。公式ローダーが IR part を持たない通常の
`.olean` を IR 元に選ぶケースもこの経路で読み取ります。公式の選択規則では、IR part がない場合、
exported と server の読み込みは exported `.olean`、private の読み込みは private `.olean` を使います。
したがって server の通常 entries と IR entries は異なることがあります。IR part がある場合は
公式の `irData?` が選んだ part を読みます。

`tools/persistent_extension_probe.rb` は公式 `getModuleIREntries` の実測値から `Demo` の記録を取り出し、
Ruby の復元結果と exported / server / private の各範囲で比較します。検証用ファイルに `.ir` part が
無いケースでは、通常の `.olean` が公式に IR 元として選ばれることも確認しています。この比較は
IR entry の保存と読み出しの照合であり、Lean IR の生成や実行は行いません。

Ruby の `restore` に `ir_modules:` を直接渡す場合、呼び出し側が供給しなかった記録は復元できず、
通常 entries から推測して補うこともしません。空の登録済みモジュールと記録のないモジュールは、
どちらも公式 API と同じく空配列になります。拡張自体が環境に登録されていない場合は通常の状態参照と同様にエラーです。

## `getModuleEntries` の level

公式の `getModuleEntries` は `level := .exported` のとき `env.base.private.extensions` を読みます。
`:server` と `:private` はどちらも `env.serverBaseExts` を読みます。どの記録がその配列に入るかは
環境の import 範囲で決まります。たとえば server 範囲の環境では exported は公開表、server と
private は server 表を返します。private 範囲で取り込んだ環境では serverBaseExts も private の
main 表を使うため、server と private の結果は同じです。

Ruby でも `get_module_entries(env, module, level: ...)` で同じ環境の表を選べます。
公式 Lean API と同じく、Ruby も level 省略時は `:exported` を使います。
`Olean.read` が選んだ単一の表を読む従来動作が必要な場合は `level: :selected` を指定します。
直接 `restore` する場合は `module_entries_by_level: { exported: ..., server: ... }` に公式 API から
得たモジュール記録を渡します。`:private` は `:server` と同じ表を参照します。

```lean
let idx := (env.getModuleIdx? `Notes).get!
rubyEntries.getModuleEntries env idx                 -- level 省略 = .exported
rubyEntries.getModuleEntries env idx .server
rubyEntries.getModuleEntries env idx .private
```

```ruby
notes.get_module_entries(env, "Notes") # :exported
notes.get_module_entries(env, "Notes", level: :server)
notes.get_module_entries(env, "Notes", level: :private)
```

```mermaid
flowchart LR
  E["同じ Environment"] --> X["extensions の imported entries"]
  E --> S["serverBaseExts の imported entries"]
  L1["省略 / level: exported"] -->|読む| X
  L2["level: server"] -->|読む| S
  L3["level: private"] -->|読む| S
  X --> R1["get_module_entries"]
  S --> R2["get_module_entries"]
```

`tools/persistent_extension_probe.rb` は一つの Lean 環境に対して3つの level を指定し、公式 API の
実測結果を Ruby の3つの呼び出しと照合します。通常の `.olean` の exported/server/private 表を
読み分けるテストも行います。

## 実装を追う順番

1. [Ruby の状態管理](../lib/persistent_extension.rb) で、追加と復元が更新する欄を見比べます。
2. [extension_rows](../tools/olean.rb) が登録名、公開範囲、値を JSON 配列の文字列にします。Hash のキーは文字列に限ります。
3. [Lean 側の登録](../tools/RubyEntries.lean) で、各文字列を配列に追加します。
   `addImportedFn` が空配列を返すのは、親の記録を子の出力に混ぜないためです。
   親の記録は公式 API の `getModuleEntries` で読めます。
4. [比較テスト](../tools/persistent_extension_probe.rb) では、Lean から公開用の記録を直接取り出し、Ruby では全範囲と親子関係を確認します。

```sh
ruby -r ./tools/persistent_extension_probe -e 'PersistentExtensionProbe.compare'
```

この形式で復元できるのは `MiniLean.RubyEntriesV1` に登録した JSON の記録です。
任意の Lean 拡張の型や初期化処理、通常の Ruby の `EnvExtension` の状態は復元しません。
Lean 側で型情報を消去した配列を登録名に基づいて読み戻すため、信頼できる同じ環境のファイルだけを使用してください。
