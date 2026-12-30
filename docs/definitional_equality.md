# 定義的等価性の比較順

Lean 4.37.1 の `Kernel.isDefEq` は、同じ項かを先に調べ、反射で決まる Bool と証明の無関係性を確認してから簡約します。通常の簡約と遅延した定義展開を試し、必要になったときに関数の η、構造体の η、文字列展開、単位型の規則を使います。

```mermaid
flowchart TD
  A["式 t と s"] --> B["構文一致・束縛・Sort を比較"]
  B -->|未決| C["Bool.true への反射簡約"]
  C -->|未決| D["証明なら命題型を比較"]
  D -->|未決| E["安価な簡約と遅延 δ 展開"]
  E -->|未決| F["射影・適用を比較"]
  F -->|未決| G["関数 η"]
  G -->|未決| H["構造体 η"]
  H -->|未決| I["文字列展開"]
  I -->|未決| J["フィールドなし単位型"]
```

Ruby の [比較処理](../lib/reduction.rb) もこの順で比較します。適用された関数どうしは、先に関数部分を合わせ、引数を左から調べます。定義展開の候補を選ぶ段階だけは、公式カーネルと同じく最後の引数から比較します。射影では対象を先に比べ、対象が揃わなければフィールドを取り出す経路を試します。

公式側は [DefEq.lean](../tools/DefEq.lean)、Ruby 側は [def_eq_probe.rb](../tools/def_eq_probe.rb) で同じ入力を比較します。比較行が一つでも違えばプローブは失敗します。追加した入力は、構造体値と全射影から組み立てた値、二つの単位型値、同じ命題の別証明、別名を通した証明、関数 η、および β 簡約を含む関数 η です。

Lean 4.37.1 の公式 [src/kernel/type_checker.cpp](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/type_checker.cpp) では、証明の無関係性は `is_def_eq_proof_irrel`、関数 η は `try_eta_expansion_core`、構造体 η は `try_eta_struct_core`、単位型は `is_def_eq_unit_like` が扱います。追加した全ケースで公式と Ruby の受理結果が一致し、既存の負例も偽のままです。

```sh
ruby tools/def_eq_probe.rb
ruby -Itest test/def_eq_test.rb
```
