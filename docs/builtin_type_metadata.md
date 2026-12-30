# 組み込み宣言の照合

公式 Lean 4.37.1 の組み込み宣言 19 件について、宣言の種類、安全性、簡約ヒント、宇宙パラメータ名、型、本体を Ruby から照合する。型と本体は束縛変数名と暗黙性、定数に付く宇宙レベル、`Nat.add` の型注釈も含めて比較する。宇宙レベルの数値表記は Lean の `succ` 構造へ変換するが、宇宙パラメータ名や内部名は置き換えない。

```text
公式 Lean 4.37.1 ──宣言を書き出す──> ModuleReplay ──> 依存先も検査した環境
                                                        │
                                                        └─ 19 件を全項目で照合

MiniLean::Prelude ────────────────> 学習用環境 ─────────> 型・種類・安全性・簡約ヒントを照合
                                                        (本体は別実装)
```

最初の比較では `Eq` の宇宙パラメータ名、`Eq`・`List`・`Subtype` の束縛名と暗黙性、`String.ofList` と `Char.ofNat` の引数名、後二者の簡約ヒントに差が見つかった。Ruby 側を公式宣言に合わせた。`Nat.add` の型に付く注釈も照合から落とさない。

公式本体を使う環境は `ModuleReplay.checked_environment` が依存宣言を検査して作る。`Nat.add`、`String.ofList`、`Char.ofNat` を含む全 19 件で、公式 Lean の型と本体が一致する。`MiniLean::Prelude` は別の学習用環境で、再帰や文字列の構築を短い式で見られるようにしてある。

Ruby から公式本体の環境を使う例:

```ruby
require_relative "tools/builtin_type_probe"

lean_environment = BuiltinTypeProbe.exact_environment
info = lean_environment.constant_info("Nat.add")
puts info.value.inspect
```

この呼び出しは毎回専用の一時ディレクトリへ `ModuleReplay.export("Init.Data.String.Basic")` を出力し、依存先を検査してから環境を返す。共有キャッシュを使う場合は `BuiltinTypeProbe.exact_environment(use_cache: true)` を明示する。学習用環境は `MiniLean::Prelude.new` で別に作る。

Ruby 単体の回帰テストは `ruby -Itest test/builtin_type_test.rb`、公式 Lean との全項目照合は `ruby tools/builtin_type_probe.rb` で実行できる。照合は共有キャッシュを使わず、毎回別の一時ディレクトリで export する。キャッシュの読み込みを検査する場合は PowerShell で `$env:BUILTIN_USE_CACHE='1'; ruby tools/builtin_type_probe.rb` とする。ヘッダーと宣言ファイルの hash が合わなければ、キャッシュ読み込みは失敗する。
