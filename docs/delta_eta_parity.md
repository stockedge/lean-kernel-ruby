# δ 簡約と関数 η の判定

Lean 4.37.1 の `type_checker.cpp` では、δ 簡約の候補は式の head が定数で、その定義本体があり、宇宙引数の数が宣言と一致するときに限られる。両側が定義なら reducibility hint を比べ、高い通常優先度の側を先に展開する。同じ優先度なら両側を展開する。abbrev は通常定義より先に展開し、opaque hint は相手側を先に展開させる。これらの hint は展開順を決めるもので、定義を等価性から永久に隠す指定ではない。

Ruby の `priority` と `unfold_pair` はこの順序を再現する。片側が射影式なら、先に射影を簡約してから定義を選ぶ経路もある。比較できる定数 head の universe levels と引数は、本体展開前に検査する最適化がある。既存の `tools/regular_probe.rb` が大規模な関数適用・射影の列を公式 kernel と比較し、今回の `tools/DeltaEta.lean` / `tools/delta_eta_probe.rb` は優先度の向き、同値な別優先度、abbrev、opaque、宇宙代入を小さな例で直接比較する。

```text
両辺を WHNF
    │
    ├─ 同じ定数 head / 引数 ── 等しいと判定できるか確認
    │
    └─ δ 候補を選択
         ├─ 一方のみ定義: 定義側を展開
         ├─ hint が異なる: 優先側を展開
         └─ hint が同じ: 両側を展開

λ と関数値の比較
    │
    └─ 関数型を WHNF して Π なら、関数値を新しい変数へ適用
         └─ λ 本体と η 展開した式を比較
```

関数 η は左右どちら向きにも試す。Ruby は対象の型を `known_type` から得て WHNF し、Lean の `infer_type` と同じ Π 判定を行う。テスト例では、Π 型の定義別名を介した η、逆向き比較、異なる本体の拒否を確認する。

Lean を使わない focused test は `ruby -Itest test/delta_eta_test.rb`、公式 kernel との比較は `ruby tools/delta_eta_probe.rb` で実行できる。
