# 宇宙レベルの公式照合

`tools/levels_parity_probe.rb` は、`imax`、`max`、`succ`、parameter、metavariable を含む113個の式を
公式 Lean 4.37.1 と Ruby で評価します。各式の正規形に加え、全12,769組で等価性と両方向の大小関係を
比較します。ケースには演算子の入れ子、複合名・番号付き名、同種 `imax` の24段連鎖も含めています。

```mermaid
flowchart TD
  A[Lean と Ruby が同じ式群を構築] --> B[C++ level.cpp normalize / Ruby normal]
  A --> C[C++ is_equivalent / Ruby equal?]
  A --> D[C++ is_geq / Ruby leq?]
  B --> E[113個の正規形を照合]
  C --> F[12,769組の等価性を照合]
  D --> G[12,769組の両方向の大小を照合]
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

実測ではC++とRubyの正規形113件、関係12,769組が一致しました。高水準 Lean `Level.normalize` は
26/113件でC++と異なる木の形を返します。たとえば入力 `max 1 (max u v)` はC++では
`max 1 (max u v)`、Lean APIでは `max (max 1 u) v` になります。どちらも同じレベルを表しますが、
正規化時の `max` の並べ方・結合の仕方が異なります。`Level.geq` とC++ `is_geq` の判定差は
12,769組中0件でした。この実装ではkernelのC++正規形を基準にし、Lean APIの構文差を混ぜません。

等価性は Lean 4.37.1 の `is_equivalent` に合わせ、同じ木なら受理し、それ以外は `normalize` 後の木を
構造比較します。ここでは大小関係から等価性を推測しません。`LevelsParity.lean` と Ruby fixture は raw
`Level.imax u 1` と `mkLevelIMax' u 1` の結果を両方含めます。後者は smart constructor により直接の `max u 1`
になります。C++ kernel normalizer は raw imax 分岐で `max u 1` の順序を保ちますが、直接の max 分岐では
`max 1 u` に並べ替えます。そのため C++ `is_equivalent` はこの二つを同値としません。Lean の高水準
`Level.normalize` は raw imax も `max 1 u` に正規化するので、こちらとは結果が異なります。

## `check_system` と heartbeat

Lean 4.37.1 の `level::is_equivalent` は `check_system("level constraints")` を呼びます。この呼び出しは
既定の `do_check_interrupted=false` を使うため、スタックとメモリを確認しますが、heartbeat と cancel token は
確認しません。Ruby の `Levels.equal?` は渡された有効 budget で同じメモリ確認を行い、heartbeat は増やしません。

sort や同名 constant の defeq は `type_checker::is_def_eq_core` 側の `check_system(..., true)` で heartbeat を
確認します。その外側の check が 1 heartbeat を消費し、内側の universe level 比較は追加分を消費しません。
native probe は既に上限を超えた heartbeat の下で `is_equivalent` を直接呼び、同一 level と raw imax / smart max の
両方が例外なしに true / false を返すことを確認します。さらに polymorphic axiom `Budgeted.{u}` を環境に登録し、
`sort (max u 0)` / `sort u` は上限 1 で、`Budgeted (max u 0)` / `Budgeted u` は上限 5 で通ることを native と
Ruby で照合します。constant の比較は他の型検査 check も行うので必要な総数は 5 ですが、level equivalence 自身は
heartbeat を追加しません。Ruby tests は level comparison がメモリ check を維持することも検査します。

```mermaid
flowchart TD
  A[sort / constant defeq] --> B[type_checker check_system true]
  B --> C[heartbeat / cancel / memory]
  B --> D[level is_equivalent]
  D --> E[stack / memory only]
  D -. heartbeat は増やさない .-> F[比較結果]
```

```mermaid
flowchart LR
  A[入力 a] --> C[C++ normalize a]
  B[入力 b] --> D[C++ normalize b]
  C --> E{正規化木が同一?}
  D --> E
  E -->|yes| T[等価]
  E -->|no| F[非等価]
```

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
