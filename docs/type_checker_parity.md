# 型推論と型検査を照合する

Lean 4.37.1 の `src/kernel/type_checker.cpp` は `infer_type_core(e, infer_only)` を共有し、
`type_checker::infer` は `infer_only := true`、`type_checker::check` は `false` を渡します。
前者は「項が型付け可能ならその型は正しい」という契約で、引数などの検査を省くことがあります。
後者は項全体を検査してから型を返します。

```mermaid
flowchart TD
  E["式 e"] --> C["infer_type_core(e, mode)"]
  I["type_checker::infer"] -->|infer_only = true| C
  K["type_checker::check"] -->|infer_only = false| C
  C --> A["infer_app"]
  A -->|true: 引数型の照合を省略| T["結果の型を返す"]
  A -->|false: 関数型と引数型を照合| V["検査済みの型を返す"]
  C --> P["infer_proj"]
  P -->|どちらの mode でも射影形状と Prop 消去を検査| T
```

## Ruby の入口

`kernel_infer_type(term, context)` は公式 infer-only 経路を使い、`kernel_check(term, context)` は
完全な検査を行って型を返します。既存の `check(term, expected)` は期待型との定義的等価性も調べる
Ruby 用ヘルパーです。C++ の `type_checker::check(expr, levelParams)` と同じ役割の入口は
`kernel_check` です。

```ruby
k = MiniLean::Prelude.new
nat = k.const("Nat")
k.declare("f", k.pi(nat, nat))
term = k.app(k.const("f"), k.const("True.intro"))

k.kernel_infer_type(term) # Nat: infer-only は不正な引数の型を照合しない
k.kernel_check(term)      # 例外: Nat ではない引数を拒否
```

公式 C++ 実装では `infer_constant`, `infer_lambda`, `infer_app`, `infer_let` が mode によって検査を
省略します。特に `infer_type_core` は infer-only のとき sort の universe parameter membership を
検査しません。Ruby の既存 `known_type` は `infer_only` と同じ最適化を使っていましたが、atomic な
sort を通常 `infer_core` に渡して membership まで調べていました。`known_type_core` に sort 専用の
経路を追加し、レベル式の形は確認しつつ、宣言の parameter set への所属は検査しないよう揃えました。

## 射影と Prop 消去

公式 `infer_proj` はどちらの mode でも射影対象の型、inductive 名、constructor 数、parameter と
index の個数、field の範囲を検査します。対象型が Prop の場合、選ぶ field は Prop でなければ
なりません。先行 field は、後続 field の型がその binder に依存するときに Prop であることも
要求します。この制約は infer-only でも省略されません。

Ruby の外側変数は de Bruijn index で表し、公式 C++ の local context は fvar で表します。
そのため、field binder の除去で index を下げる必要があるかと、Prop 消去のため field binder 自体が
依存先に現れるかを別々に調べます。`has_loose_bvars?` は substitution の要否を決め、外側変数も
含む loose variable があれば index を調整します。`uses_binder?` は Prop の依存 field 判定に使い、
現在の field binder そのものが後続型に現れるかだけを調べます。

```mermaid
flowchart LR
  R["後続 field の型 rest"] --> L["has_loose_bvars?\n現在・外側の loose index"]
  L -->|あり| S["proj を代入し index を調整"]
  L -->|なし| N["rest をそのまま使う"]
  R --> B["uses_binder?\n現在の field binder"]
  B -->|Prop 対象で依存あり| Q["先行 field も Prop か検査"]
  B -->|依存なし| X["先行 field の Prop 検査を省略"]
```

回帰テストでは `DepProp` の proof field が外側の Nat 変数に依存し、先行 Nat field には依存しない
例を使います。proof projection は受理し、外側変数の de Bruijn index も保ちます。一方、Prop から
Nat witness を取り出す projection は infer-only と checked の両方で拒否されます。

## 公式 probe の範囲

`tools/type_checker_infer_parity_probe.rb` は公式 Lean 4.37.1 の C++ `type_checker::infer` を直接呼びます。
公式側と Ruby 側が同等の式と期待型を個別に構築し、各側で推論結果と期待型を比較して出したコード列を
照合します。13ケースは
不正適用、λ/Π、let、metadata、universe、loose bvar、依存 let を含みます。最後の2ケースは期待型の
binder 名だけ、または binder info だけを変え、C++ がコード2（推論成功・型不一致）を返すことも
assert します。C++ 側の式比較は `lean_expr_equal` を使うため、Lean の `Expr ==` が無視する binder
annotation も比較対象です。コード0は kernel rejection、1は厳密一致、2は推論成功後の不一致、3は
stack-space exception です。予期しない例外は probe を異常終了させます。

```mermaid
flowchart TD
  subgraph Native[公式 Lean/C++]
    A[Lean main が入力と期待型を構築] --> B[type_checker::infer]
    B --> C[推論型と期待型を厳密比較]
    C --> D[公式コード列]
  end
  subgraph Ruby[Ruby]
    E[Ruby が同等入力と期待型を構築] --> F[kernel_infer_type]
    F --> G[推論型と期待型を比較]
    G --> H[Rubyコード列]
  end
  D --> I[2つのコード列を照合]
  H --> I
```

### C++ probe のビルド再現

前提は Lean 4.37.1 の公式インストール、同梱 `lean`/`leanc`/`clang`、`git` と clang のターゲット
`x86_64-w64-mingw32` 用 GCC/MinGW ヘッダーです。Lean の C++ 標準ライブラリヘッダーは配布物に
含まれないため、LLVM `llvmorg-23.1.3` の `libcxx/include` を使います。Lean ソースは tag
`v4.37.1`（commit `6be762c4573d467cf3159beda61a8e74cc269a36`）、LLVM headers は tag
`llvmorg-23.1.3` を使います。下記の source checkout と生成物は一時依存で、リポジトリには含めません。

PowerShell で checkout と libc++ の設定ファイルを用意します。

```powershell
$scratch = Join-Path $env:LOCALAPPDATA "Temp\lean-infer-parity"
New-Item -ItemType Directory -Force $scratch | Out-Null
$leanSource = Join-Path $scratch "lean4-v4.37.1"
$llvmSource = Join-Path $scratch "llvm-project-23.1.3"
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover/lean4.git $leanSource
git clone --filter=blob:none --no-checkout --branch llvmorg-23.1.3 https://github.com/llvm/llvm-project.git $llvmSource
git -C $llvmSource sparse-checkout init --cone
git -C $llvmSource sparse-checkout set libcxx/include
git -C $llvmSource checkout
$libcxx = Join-Path $llvmSource "libcxx\include"
@'
#define _LIBCPP_HARDENING_MODE_DEFAULT 2
#define _LIBCPP_ASSERTION_SEMANTIC_DEFAULT 4
#define _LIBCPP_ASSERTION_HANDLER(message) ((void)0)
#define _LIBCPP_HAS_LOCALIZATION 1
#define _LIBCPP_HAS_WIDE_CHARACTERS 1
'@ | Set-Content -Encoding ascii (Join-Path $libcxx "__config_site")
New-Item -ItemType File -Force (Join-Path $libcxx "__assertion_handler") | Out-Null
```

この `__config_site` は調査で使った Lean 配布版 libc++ の hardening 値と Windows localization 設定です。
続いて、リポジトリにあるビルドスクリプトを実行します。スクリプトはインストール済み Lean の prefix と
GCC/MinGW の include/lib を検出し、C/C++ を別々にコンパイルして Lean runtime と静的リンクします。

```powershell
.\tools\build_type_checker_infer_native.ps1 -LeanSourceRoot $leanSource -LibcxxInclude $libcxx
ruby tools/type_checker_infer_parity_probe.rb
```

Lean main が kernel module と stack runtime を初期化するため、C++ wrapper は再初期化しません。
全 runtime は同じ executable に静的リンクします。

実行 probe は既定で `tmp/type_checker_infer_native.exe` を呼びます。別パスなら
`$env:LEAN_INFER_NATIVE` を設定します。C++ source checkout と libc++ headers のパス、MinGW の
system include はコンパイル時だけ必要です。

旧 `tools/type_checker_parity_probe.rb` は Lean `Environment.addDeclCore` を使った declaration check
の比較です。infer-only の返り値は測りません。こちらも型違いの適用、universe、Prop 消去の受理・拒否を
照合し、不一致時に失敗します。

```sh
ruby tools/type_checker_infer_parity_probe.rb
ruby -Itools -e 'require_relative "tools/type_checker_parity_probe"; TypeCheckerParityProbe.compare'
ruby -Itest test/type_checker_parity_test.rb
```

参照: [Lean 4.37.1 `type_checker.cpp`](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.cpp) ・
[Lean 4.37.1 `type_checker.h`](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.h)
