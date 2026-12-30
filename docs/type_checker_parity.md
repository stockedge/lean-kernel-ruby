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

`tools/type_checker_parity_probe.rb` は Lean 4.37.1 の `Environment.addDeclCore` で実際の declaration
check を行います。型違いの application、未宣言 universe parameter、Prop からの data projection が
拒否され、proof field projection が受理されることを照合します。不一致があれば probe は失敗します。

この Lean 側 probe は declaration check を使います。配布中の Lean スクリプト API は C++
`type_checker::infer` を直接呼ぶ入口を公開していません。そのため infer-only の戻り値そのものは
公式 probe の実測値として扱いません。公式 C++ `type_checker::infer` と Ruby の
`kernel_infer_type` の契約を照合し、同じ入力の公式 checked declaration の受理・拒否は native probe
で確認します。

```sh
ruby -Itools -e 'require_relative "tools/type_checker_parity_probe"; TypeCheckerParityProbe.compare'
ruby -Itest test/type_checker_parity_test.rb
```

参照: [Lean 4.37.1 `type_checker.cpp`](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.cpp) ・
[Lean 4.37.1 `type_checker.h`](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.h)
