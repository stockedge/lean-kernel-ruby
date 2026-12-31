# Syntax.missing を含む metadata 比較の予算

`DataValue.ofSyntax Syntax.missing` の予算消費に一単位の差があった。`Syntax.missing` 自体は Lean runtime で即値なので、子の payload は追加単位を消費しない。一方、その値を持つ `DataValue.ofSyntax` は一つの構成子フィールドを持つため、比較時に一単位を消費する。Ruby は payload が heap object かどうかでこの親フィールドまで省いていた。

修正後は、`Syntax.missing` の payload が即値でも `DataValue.ofSyntax` のフィールドを一つ数える。ほかの Syntax payload は従来どおり再帰的に数える。

```mermaid
flowchart TD
  A[λ 式の比較] --> F[λ node: 1]
  F --> G[mdata node: 1]
  G --> B[metadata の KVMap entry: 1]
  B --> C[左 DataValue.ofSyntax: 1]
  B --> D[右 DataValue.ofSyntax: 1]
  C --> E[Syntax.missing: 0]
  D --> I[Syntax.atom の fields と string]
  E --> H[合計: 9]
  I --> H
```

Lean の根拠は [`expr_eq_fn.cpp:152-171`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp#L152-L171) の `charge_payload` (`cnstr_num_objs` を先に消費し、その後に子をたどる)、[`expr_eq_fn.cpp:182-208`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp#L182-L208) の Syntax 比較と KVMap entry 消費である。[`Lean/Expr.lean:487-489`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Expr.lean#L487-L489) では Expr の hash が mdata payload を含めないため、比較は metadata payload まで進む。Ruby の修正は [`budgeted_expr_equality.rb`](../lib/budgeted_expr_equality.rb) の `charge_data_value_syntax` にある。

二つの λ 式は本体の metadata に `Syntax.missing` と `Syntax.atom` を置き、束縛名も変える。Expr の hash は metadata を含めないため、比較は payload まで進む。予算10では比較が偽となり9単位を加算する。予算8では string の2単位を残量1で消費できず、未確定のまま7単位だけ加算する。

```powershell
ruby -Itest test/heartbeat_accounting_test.rb --name '/missing_syntax_metadata/'
```

native 版の同じ2境界をテストする:

```powershell
$env:MINILEAN_NATIVE_PROBES = '1'
ruby -Itest test/heartbeat_accounting_test.rb --name '/missing_syntax_metadata/'
```

Lean 4.37.1 の native 比較を実行するには、既存の heartbeat native wrapper をビルドしてから専用の2境界probeを実行する。

```powershell
$leanSourceRoot = Join-Path $env:TEMP 'lean4-v4.37.1-typechecker-src'
$libcxxInclude = Join-Path $env:TEMP 'llvm-23.1.3-libcxx-headers/libcxx/include'
.\tools\build_heartbeat_accounting_native.ps1 -LeanSourceRoot $leanSourceRoot -LibcxxInclude $libcxxInclude
ruby tools/heartbeat_metadata_probe.rb
```
