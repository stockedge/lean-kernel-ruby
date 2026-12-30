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
