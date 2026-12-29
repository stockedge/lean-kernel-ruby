# Ruby で作った宣言を Lean で使う

Lean 4.37.1 と Ruby が入った環境で、リポジトリのルートから試せる。
依存先をすべて含むカーネル宣言を一つの通常の `.olean` にまとめる。
ファイル形式の読み書きには公式ランタイムを使う。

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

## 再現試験と範囲

`ruby tools/olean_probe.rb` は Lean が単独で作ったファイルの読み込み、
Ruby から保存した22宣言の読み戻し、Lean 側での二つの定理の検査、
不正な定義の保存拒否と既存ファイルの保全を確認する。
[試験のソース](../tools/olean_probe.rb) では各段階を個別に読める。

- 読み込みは信頼できる、同じバージョンとプラットフォームのファイルに限る。
  ネイティブ形式をランタイムで開いた後に Ruby の再検査が始まる。
- 保存対象は自己完結した宣言群。復元時に外部 import があるファイルは拒否する。
  複数モジュールの依存関係を追う試験には [既存の再検査手順](tests.md) を使う。
- 元のモジュール境界、公開範囲、拡張の状態、実行用 IR、
  診断カウンタは保存しない。補助的な Ruby の状態も引き継がない。
- Ruby で組み立てた無名の束縛には表示名 `_` を使う。
  相互再帰する定義にはメンバー全員を `all` に指定する。
