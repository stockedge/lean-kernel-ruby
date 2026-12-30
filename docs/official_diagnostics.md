# 公式カーネル診断

`MiniLean::Error#message` は、既存のRubyテストや教材で使う短い説明を保ちます。`#official_message` は
Lean 4.37.1 の `Kernel.Exception.toMessageData` に合わせ、`(kernel)` の接頭辞、例外別の順序、式の
インデントを表示します。例外の種類と引数は `kind`、`details`、`kernel_arguments` から引き続き取得できます。

```mermaid
flowchart TD
  A[型検査で失敗] --> B[MiniLean::Error]
  B --> C[kind / details]
  B --> D[kernel_arguments]
  B --> E[従来の message]
  B --> F[official_message]
  F --> G[Kernel.Exception の種類別テンプレート]
  G --> H{式の形を判定}
  H --> I[Πの依存性と結果を整形]
  H --> J[関数位置と引数位置を整形]
  H --> K[局所文脈とシャドウ名を解決]
  H --> L[宇宙レベルの優先順位を整形]
  I --> M[Lean公式に沿った表示]
  J --> M
  K --> M
  L --> M
```

式の表示は `Expr.toString` の実測を基にし、Π型では命題を返す場合の `∀`、通常の関数型の `→`、四種類のbinder infoを分けます。命題かどうかは保存された環境の宣言情報から調べ、表示用の検査は独立した環境とheartbeat予算で行います。匿名binderは `_` を保ち、名前付きbinderの参照はde Bruijn indexで解決します。関数位置のlambdaとlet、適用引数内の複合式は括弧と改行位置を専用probeで照合しています。`max` と `succ` が混在する宇宙レベルも括弧の優先順位を保ちます。

```ruby
begin
  checker.kernel_check(checker.app(checker.const("Nat.succ"), checker.const("Nat")))
rescue MiniLean::Error => error
  error.message
  # => expected ["const", "Nat", []], inferred ["sort", 1]

  error.official_message
  # => (kernel) application type mismatch
  #      Nat.succ Nat
  #    argument has type
  #      Type
  #    but function has type
  #      Nat → Nat
end
```

`tools/Diagnostics.lean` は公式 `Kernel.Exception.toMessageData` を使って表示を出力します。
`tools/diagnostic_probe.rb` はこの出力を Ruby の `official_message` と比較し、種類・引数・表示を照合します。これまでの26例の例外比較は維持しています。`tools/DiagnosticPretty.lean` と `tools/diagnostic_pretty_probe.rb` はPi、shadowing、宇宙レベル、lambda・let・複合適用の追加21例を比較します。
`test/official_diagnostics_test.rb` と `test/diagnostic_pretty_test.rb` は固定した公式表示をRubyだけで検査します。定理の型不一致では失敗した宣言名と期待型を `Error` に保存するため、救済側で情報を足さずに `error.official_message` を呼べます。従来の `error.message` は短いRuby向け説明のままです。

```sh
ruby tools/diagnostic_probe.rb
ruby -Itest test/official_diagnostics_test.rb
ruby tools/diagnostic_pretty_probe.rb
ruby -Itest test/diagnostic_pretty_test.rb
```

Ruby側の表示は教育用の式整形器を使います。確認した例外テンプレートと標準的な式表示は公式と一致しますが、Leanの全 Pretty Printer option や利用者定義の記法までは再現しません。
表示範囲外でも `message` と構造化された例外情報は利用できます。
