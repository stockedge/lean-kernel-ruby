# 複合した定義的等価性の差分検査

`Subtype` を使い、構造体 η、証明の無関連性、metadata、値に依存する射影、展開 hint を一つの決定的な行列で組み合わせる。型は `Subtype (fun n : Nat => n = n)`。値の射影は `Nat` を返し、証明の射影の型はその値に依存する。

```text
定義された Subtype 値
        │  hint に従い δ 展開
        ├─ val 射影 ───────────── 値が等しいか
        ├─ proof 射影 ─────────── 同じ命題の証明を比較
        └─ val / proof から再構築 ─ 構造体 η を試す
                ▲
       metadata は比較中に外す
```

20 個の seed は同じ規則で再現できる。各 seed で通常 hint の高さが異なる定義、abbrev、opaque hint の定義から左右を選び、片側または両側に metadata を付ける。さらに同じ値を異なる公理証明で構築し、異なる値の例も含める。Lean と Ruby の両方で比較前に `Kernel.check` / `kernel_check` を呼び、左右の型も定義的に等しいことを確認する。範囲外の証明を使うケースは比較に入れない。

公式 Lean との全 100 ケースの比較は `ruby tools/composed_defeq_probe.rb`、Ruby 側の固定行列テストは `ruby -Itest test/composed_defeq_test.rb` で実行できる。現在の比較では 100 件すべて一致し、値が違う 8 件は false、残り 92 件は true になる。差分が出た場合は probe が seed と経路名を表示する。
