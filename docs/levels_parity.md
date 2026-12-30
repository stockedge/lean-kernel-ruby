# 宇宙レベルの公式照合

`tools/levels_parity_probe.rb` は、`imax`、`max`、`succ`、parameter、metavariable を含む111個の式を
公式 Lean 4.37.1 と Ruby で評価します。各式の正規形に加え、全12,321組で等価性と両方向の大小関係を
比較します。ケースには演算子の入れ子、複合名・番号付き名、同種 `imax` の24段連鎖も含めています。

```mermaid
flowchart TD
  A[Lean と Ruby が同じ式群を構築] --> B[C++ level.cpp normalize / Ruby normal]
  A --> C[C++ is_equivalent / Ruby equal?]
  A --> D[C++ is_geq / Ruby leq?]
  B --> E[111個の正規形を照合]
  C --> F[12,321組の等価性を照合]
  D --> G[12,321組の両方向の大小を照合]
  A --> J[Lean Level API を独立照合]
  J --> K[正規化の構文差を計測]
  J --> L[大小判定の差を計測]
  E --> H[不一致なら probe が失敗]
  F --> H
  G --> H
```

公式の `src/kernel/level.cpp` では `normalize`, `is_equivalent`, `is_geq` が正規化・等価性・順序を
実装します。`tools/levels_native.cpp` はこの3つをFFIから直接呼び、正規形と関係ビットを出力します。
同じ native driver から `Kernel.isDefEq` と `Level.geq` も呼び、C++実装との整合を記録します。
Ruby は C++ の `normalize` 返り値を `MiniLean::Levels.normal` と構造比較し、`is_equivalent` と
`is_geq` の全ペアを `equal?` と `leq?` に照合します。Lean の高水準 `Level.normalize` は C++ の
`is_norm_lt` と順序規則が異なる箇所があるため、probeは両者の差を別に数え、カーネル比較の判定には
C++ `level.cpp` の結果を使います。

実測ではC++とRubyの正規形111件、関係12,321組が一致しました。高水準 Lean `Level.normalize` は
25/111件でC++と異なる木の形を返します。たとえば入力 `max 1 (max u v)` はC++では
`max 1 (max u v)`、Lean APIでは `max (max 1 u) v` になります。どちらも同じレベルを表しますが、
正規化時の `max` の並べ方・結合の仕方が異なります。`Level.geq` とC++ `is_geq` の判定差は
12,321組中0件でした。この実装ではkernelのC++正規形を基準にし、Lean APIの構文差を混ぜません。

```powershell
.\tools\build_levels_native.ps1 -LeanSourceRoot <Lean-4.37.1-source> -LibcxxInclude <libcxx/include>
```

```sh
ruby tools/levels_parity_probe.rb
ruby -Itest test/levels_parity_test.rb
```

`tools/LevelsParity.lean` が公式側の式を生成し、`tools/build_levels_native.ps1` がLean runtimeと
Lean 4.37.1 静的ライブラリに `tools/levels_native.cpp` をリンクします。ソースと libc++ include の用意は
[型検査 parity の再現手順](type_checker_parity.md#c-probe-のビルド再現) と同じです。
MinitestはRuby単独で実行できる固定期待値を検査し、Lean/C++との生成式比較は別コマンドのprobeで行います。
