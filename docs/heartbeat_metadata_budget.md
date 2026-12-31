# Syntax metadata 比較の予算

`DataValue.ofSyntax Syntax.missing` の比較では、`Syntax.missing` 自体が即値でも `DataValue.ofSyntax` のフィールドを一つ数える。二つの異なる wrapper を持つ同値な mdata 式は、mdata Expr 1、KVMap entry 1、左右の DataValue wrapper 1ずつで計4単位となる。`Syntax.missing` は即値なので0単位、共通の Sort child は pointer identity で走査を省く。

追加の直接比較では、匿名親を持つ `Name.str` と `Name.num` のコンストラクタも、即値フィールドを含む2フィールドとして数える。大きな Nat は GMP の limb 数に limb 幅を掛けたサイズで、ここでは64bit limb ごとに8単位となる。`SourceInfo.synthetic` の canonical は scalar Bool なので pointer field の走査対象外となり、heap フィールドは位置2つだけである。node の子配列は要素数を数えてから各子を深さ優先で調べる。

```mermaid
flowchart TD
  A[λ 式の比較] --> F[λ node: 1]
  F --> G[mdata node: 1]
  G --> B[metadata の KVMap entry: 1]
  B --> C[左 DataValue.ofSyntax: 1]
  B --> D[右 DataValue.ofSyntax: 1]
  C --> E[Syntax.missing: 0]
  D --> I[Syntax.atom の fields と string]
  E --> H[左右の payload 全体を課金]
  I --> H
```

Lean の根拠は [`expr_eq_fn.cpp:152-171`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp#L152-L171) の `charge_payload` (`cnstr_num_objs` を先に消費し、その後に子をたどる)、[`expr_eq_fn.cpp:182-208`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr_eq_fn.cpp#L182-L208) の Syntax 比較と KVMap entry 消費である。MPZ の単位は pinned runtime の [`mpz.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/runtime/mpz.cpp) の `size_in_bytes` が limb 数×limb幅を返すことに従う。[`Lean/Expr.lean:487-489`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Expr.lean#L487-L489) では Expr の hash が mdata payload を含めないため、比較は metadata payload まで進む。Ruby の計算は [`budgeted_expr_equality.rb`](../lib/budgeted_expr_equality.rb) にある。

確認した native/Ruby 行は、`Syntax.missing` と atom (予算10: false/9、予算8: exhausted/7)、匿名親 `Name.str` (false/19)、synthetic source info (false/17)、大きな `Name.num` (false/47)、入れ子 node と子配列 (false/71) で全て一致した。SourceInfo だけが違う atom は構文として等しいため、root metadata の境界は予算16で true/16、予算17でも true/16 となる。

等しい `Syntax.missing` payload も identity 条件を分けて確認する。専用 native wrapper は `DataValue.ofSyntax Syntax.missing` の object を二つ明示的に割り当て、ポインターが異なることを C++ で検査してから二つの mdata 式を比較する。異なる wrapper では予算3が exhausted、4で true (4単位)。同一の式オブジェクトを左右に渡す共有 identity 行は予算0でも true、課金0となる。

```mermaid
flowchart LR
  A[同じ Syntax.missing] --> B{DataValue object identity}
  B -->|異なる| C[entry と左右の wrapper を走査]
  C --> D[予算4で true]
  B -->|左右 Expr が同一 object| E[identity fast path]
  E --> F[予算0で true、0単位]
```

```powershell
ruby -Itest test/expr_equality_test.rb --name '/budgeted_serialized_data_values_and_syntax_payload_accounting/'
ruby -Itest test/heartbeat_accounting_test.rb --name '/syntax_metadata_budget/'
```

native 版の同じ2境界をテストする:

```powershell
$env:MINILEAN_NATIVE_PROBES = '1'
ruby -Itest test/heartbeat_accounting_test.rb --name '/syntax_metadata_budget/'
```

Lean 4.37.1 の native 比較を実行するには、既存の heartbeat native wrapper をビルドしてから専用probeを実行する。

```powershell
$leanSourceRoot = Join-Path $env:TEMP 'lean4-v4.37.1-typechecker-src'
$libcxxInclude = Join-Path $env:TEMP 'llvm-23.1.3-libcxx-headers/libcxx/include'
.\tools\build_heartbeat_accounting_native.ps1 -LeanSourceRoot $leanSourceRoot -LibcxxInclude $libcxxInclude
ruby tools/heartbeat_metadata_probe.rb
```
