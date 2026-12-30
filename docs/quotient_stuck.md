# 商型の停滞判定とWHNF

Lean 4.37.1 の `quot_is_stuck` は、`Quot.lift` と `Quot.ind` の固定位置にある major premise を一度だけ WHNF し、その結果を呼び出し側の判定関数へ渡します。major が足りない項や recursor 以外の項では、WHNF も callback も呼びません。callback が返した式または `nil` はそのまま返します。

Ruby の `quotient_is_stuck` と `quot_is_stuck` は同じ引数を受けます。`whnf:` を省略すると `self.whnf(major, ctx)` を使い、指定時は callback を一引数で呼びます。判定関数は `is_stuck:` またはブロックで指定でき、両方ある場合は `is_stuck:` を使います。

```mermaid
flowchart TD
    A[式の head と引数列を読む] --> B{Quot.lift / Quot.ind?}
    B -- いいえ --> N[nil を返す]
    B -- はい --> C{major premise がある?}
    C -- いいえ --> N
    C -- はい --> D[major premise を一度だけ WHNF]
    D --> E[is_stuck callback に渡す]
    E --> F[callback の式または nil を返す]
```

## 公式比較

`tools/build_quotient_stuck_native.ps1` は Lean 4.37.1 の `quot_is_stuck`、`inductive_is_stuck` と `type_checker::whnf` を C++ から実測する native probe を作ります。必要な Lean source と libc++ include のパスを引数に渡してから、`ruby tools/quotient_stuck_probe.rb` を実行します。この probe は公式出力と Ruby 出力を照合し、差があれば失敗します。

比較には lift と ind、major 不足、余剰引数、let、metadata、alias、未初期化環境、`Quot.mk` の不足・過剰適用を含めています。Nat recursor と `True.rec` の停滞判定も同じ native probe で照合します。alias の WHNF では Lean の `mkRawNatLit 1` を使います。`mkNatLit 1` は raw literal ではなく `OfNat` 式を作るため、比較対象には使いません。一般帰納型の WHNF は [inductive_whnf_parity_probe.rb](../tools/inductive_whnf_parity_probe.rb) で個別に比較します。別の通常テストは `ruby test/quotient_stuck_test.rb` で実行できます。
