# PredTrans replay と循環検出の調査

Std replay 23105a0 では `Lean.Order.PredTrans.instLawfulMonad` が `cyclic head reduction` で失敗した。旧実装を `git show 23105a0:lib/kernel_reduction.rb` で確認すると、`cheap_rec` はないが `cheap_proj` はある。したがって mode の欠落は調査候補だが、これだけでは再現原因と確定できない。

独立したキャッシュ回帰テストでは、同じ項・文脈を異なる reduction mode で再入でき、同じ mode の再入は循環として拒否される。これは key の意味を検証するテストで、Std 宣言の失敗を再現した証拠ではない。

```text
core_child(term, context, cheap_proj)
  └─ cycle guard
       キー = term + context + cheap_proj (+ cheap_rec)
          ├─ 同じ term/context、異なる mode → 別の計算経路として許可
          └─ 同じ term/context/mode → 再帰循環として拒否
```

以前の guard は term と context だけでキーを作っていた。そのため `cheap_proj` / `cheap_rec` の切り替わりによる再入を区別できなかった。`core_frame` は両 mode をキーに含め、同じ mode の循環検出は維持する。公式 Lean は `whnf_core` の cache table 自体を共有するため、通常の簡約結果のキャッシュ方式は変更していない。PredTrans の根本原因は、対象宣言の focused replay が成功した後に判断する。

Focused regression:

```powershell
ruby -Itest test/comparison_cache_test.rb --name '/core_cycle_guard_distinguishes_cheap_reduction_modes/'
```
