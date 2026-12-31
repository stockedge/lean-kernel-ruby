# 非同期宣言と公開側の見え方

`AsyncEnvironment` は、宣言の作業が終わる前に名前と型を通知し、内部用の環境と公開用の環境を切り替えます。Lean 4.37.1 の `Lean.Environment.addConstAsync` と `Lean.AddDecl.addDecl` に合わせ、公開側では定義や定理を型だけの公理として見せる場合があります。

```mermaid
flowchart TD
  A[宣言の種類と型を通知] --> B{公開するか}
  B -->|いいえ| H[公開表には登録しない]
  B -->|はい| C{Lean AddDecl の公開形}
  C -->|theorem| D[型だけの safe axiom を先に見せる]
  C -->|definition / opaque| E[本体と安全性が届いてから axiom を作る]
  C -->|同じ種類| F[完成した ConstantInfo を見せる]
  E --> G{safety が safe か}
  G -->|safe| I[safe axiom]
  G -->|unsafe / partial| J[unsafe axiom]
  D --> K[公開側の lookup]
  F --> K
  I --> K
  J --> K
  A --> L[to_kernel_env は検査済みの内部環境を返す]
```

## 検証で見つかった差

Lean の `Lean.AddDecl` は、定義を axiom として公開するとき `safety != .safe` を `isUnsafe` に写します。したがって `unsafe` だけでなく `partial` 定義も公開側では unsafe axiom です。Ruby は以前 `safety == :unsafe` だけを判定していたため、partial 定義を safe axiom として公開していました。現在は safe 以外を unsafe axiom とし、定理の公開 axiom は safe のままにしています。

`exported_kind` は高水準の `Lean.AddDecl` が作る公開形に合わせます。宣言と同じ種類、`:axiom`、または `nil`（非公開）を受け付けます。Lean の低水準 `addConstAsync` はより広い `ConstantKind` を引数に取れますが、ここでの入口は `Lean.AddDecl` の公開規則を表します。

`set_exporting` は module 環境でのみ公開表に切り替わります。`to_kernel_env` は公開用の縮約表ではなく、検査済みの内部環境を返します。これは Lean の `setExporting` と `toKernelEnv` の分担に対応します。

## 比較

`tools/Visibility.lean` は Lean の低水準非同期登録と高水準 `addDecl` の両方で、partial 定義が公開側では unsafe axiom、内部側では partial definition になることを出力します。`tools/extension_probe.rb` は同じ行を Ruby と照合します。

```powershell
ruby tools/extension_probe.rb
ruby test/extension_test.rb
```

公式実装: [`Lean.Environment.setExporting`](https://github.com/leanprover/lean4/blob/lean4-v4.37.1/src/lean/Lean/Environment.lean#L761-L766)、[`Lean.Environment.addConstAsync`](https://github.com/leanprover/lean4/blob/lean4-v4.37.1/src/lean/Lean/Environment.lean#L1189-L1228)、[`Lean.AddDecl.addDeclCore`](https://github.com/leanprover/lean4/blob/lean4-v4.37.1/src/lean/Lean/AddDecl.lean#L116-L153)。
