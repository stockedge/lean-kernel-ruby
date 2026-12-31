# 推論と簡約を追う

`MiniLean::Checker#with_learning_trace` はブロック内で実行された `infer` と `whnf` の呼び出しを記録します。これはカーネルの計算経路を横から記録する教材用 API です。通常の Checker では記録せず、既存の `MiniLean::Trace` オプションも変更しません。

```ruby
checker.with_learning_trace do |trace|
  type = checker.infer(term)
  reduced = checker.whnf(term)
  puts trace.render_japanese
  trace.events.each { |event| p event }
end
```

イベントは Hash で、`event` は `:start`、`:result`、`:error`、`:step` のいずれかです。`id` と `parent_id` で呼び出しの親子をたどれます。開始イベントには `operation` と入力の `inspect` 表示、終了イベントには結果の表示、失敗イベントには例外クラスとメッセージが入ります。`whnf` の内部では実際に変化した簡約段階を `:step` として記録します。`rule` は「カーネルの頭部簡約」「リテラル・プリミティブ」「Nat の加算」「定義の展開 (δ)」のいずれかです。Ruby オブジェクトそのものは保存しないため、記録後に Checker の内部状態を参照しません。

`render_japanese` はイベントを「型推論」「弱頭簡約」の木として表示し、簡約段階を `↳` で示します。これは学習者が呼び出し順と実際に変わった式を追うための表示で、Lean の診断出力形式ではありません。推論は Checker の公開 `infer` 境界を記録します。内部の比較規則や `infer_chain` による平坦化処理は個別イベントに展開しません。

記録器はブロックを抜けると必ず解除されます。例外はイベントに記録したあと、同じ例外をそのまま再送出します。ブロック内で得た `trace` は終了後も読み取れます。使用例は [`examples/learning_trace.rb`](../examples/learning_trace.rb) にあります。
