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

## 低水準 API の段階公開

Ruby には `add_const_async` もあります。これは Lean の `Environment.addConstAsync` に対応し、宣言検査は実行しません。呼び出し側が型、内部情報、公開情報、検査済み環境を順に渡します。公開側の種類は全 8 種（axiom、definition、theorem、opaque、quotient、inductive、constructor、recursor）を受け付けます。高水準 `add_decl_async` の公開規則はそのままです。

```mermaid
sequenceDiagram
  participant Caller as 呼び出し側
  participant Main as mainEnv
  participant Worker as asyncEnv
  Caller->>Main: add_const_async(kind, exported_kind)
  Caller->>Main: commit_signature(name, type, levels)
  Main-->>Main: 名前と型を公開
  Caller->>Worker: 宣言を検査して info を作る
  Caller->>Main: commit_const(info, exported_info)
  Main-->>Main: 内部情報と公開情報を別々に公開
  Caller->>Main: commit_check_env(checked_env)
  Main-->>Main: 検査済み Kernel 環境を公開
```

公開情報の署名（名前、宇宙引数、型）は内部情報と一致させます。公開情報の種類は `exported_kind` と異なってもよく、たとえば内部 axiom と公開 definition を登録できます。Lean の API と同じく、署名が合わない公開情報は拒否され、内部の完成情報は公開されません。型の段階だけは先に残るため、呼び出し側は正しい情報で再試行できます。

Lean 4.37.1 の制約として、axiom、definition、theorem 以外は、情報を commit する前に保留中の既定値を読むと `mkFallbackConstInfo` が panic します。比較では残りの種類も `addConstAsync` で作成できますが、明示的な情報を commit してから読み出しています。

```ruby
base = MiniLean::Checker.new
env = base.async_environment(module_mode: true)
job = env.add_const_async(:axiom, name: "ExportedAsDefinition", exported_kind: :definition)
type = base.sort(1)
job.commit_signature(name: "ExportedAsDefinition", type: type)
checked = job.async_env.add_decl_core(:axiom, name: "ExportedAsDefinition", type: type)
private_info = checked.find_constant("ExportedAsDefinition")
public_info = MiniLean::Environment::ConstantInfo.new(
  name: "ExportedAsDefinition", kind: :definition, levels: [], type: type,
  value: base.sort(0), safety: :safe, details: { hint: :opaque }
)
job.commit_const(checked, info: private_info, exported_info: public_info)
job.commit_check_env(checked)
```

`set_exporting` は module 環境でのみ公開表に切り替わります。`to_kernel_env` は公開用の縮約表ではなく、検査済みの内部環境を返します。これは Lean の `setExporting` と `toKernelEnv` の分担に対応します。

## 比較

`tools/Visibility.lean` は Lean の低水準非同期登録と高水準 `addDecl` の両方を出力します。Ruby 側では公開種類の違い、8 種の `ConstantKind`、不一致署名の再試行も検査します。`tools/extension_probe.rb` は Lean の出力と行単位で照合します。

```powershell
ruby tools/extension_probe.rb
ruby test/extension_test.rb
```

公式実装: [`Lean.Environment.setExporting`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Environment.lean#L762-L766)、[`Lean.Environment.addConstAsync` と commit 処理](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Environment.lean#L1189-L1320)、[`Lean.AddDecl.addDeclCore`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/AddDecl.lean#L116-L153)。
