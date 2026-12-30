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
  G --> H[局所文脈と式を整形]
  H --> I[Lean公式に沿った表示]
```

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
`tools/diagnostic_probe.rb` はこの出力を Ruby の `official_message` と比較し、種類・引数・表示を照合します。
`test/official_diagnostics_test.rb` は公式メッセージの固定例を Ruby だけで検査します。
公式比較では26種類の失敗ケースを照合します。定理の型不一致では失敗した宣言名と期待型を `Error` に保存するため、救済側で情報を足さずに `error.official_message` を呼べます。従来の `error.message` は短いRuby向け説明のままです。

```sh
ruby tools/diagnostic_probe.rb
ruby -Itest test/official_diagnostics_test.rb
```

Ruby側の表示は教育用の式整形器を使います。確認した例外テンプレートと標準的な式表示は公式と一致しますが、Leanの全 Pretty Printer option や利用者定義の記法までは再現しません。
表示範囲外でも `message` と構造化された例外情報は利用できます。
