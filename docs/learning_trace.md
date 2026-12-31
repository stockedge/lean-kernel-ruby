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

## 意味と予算の確認

trace は checker の計算結果を差し替えません。依存 identity の型検査と、identity / `Nat.add` の弱頭簡約を trace の有無で比較し、結果を `true`, `Nat`, `3`, `Nat`, `5` と照合します。同じ closed term / inferred type の組を official Lean verifier に渡し、依存 identity、beta reduction、加算は受理され、依存 domain を壊した well-typed term は型の不一致として拒まれることを確認します。

入れ子の `with_learning_trace` は内側の recorder を使い、ブロックを抜けると外側へ戻ります。失敗または `DepthExceeded` も `:error` event に記録して再送出し、budget と recorder のスコープを戻します。後から入力配列を書き換えても既存 event は変わりません。event は式オブジェクトを保持せず `inspect` 文字列を保存します。

回帰テストは `ruby -Itest test/learning_trace_parity_test.rb` です。公式 Lean 4.37.1 がない場合、公式照合テストだけが skip し、Ruby checker の parity・入れ子 scope・budget のテストは実行できます。

## REPL で試す

```text
lean> #trace (fun (x : Nat) => x) 9
項: ["app", ["lam", ["const", "Nat", []], ["var", 0], "x", "default"], ["nat", 9]]
型: ["const", "Nat", []]
弱頭簡約結果: ["nat", 9]
推論・簡約の実行木
...
```

`LearningRepl#process_line` の戻り値は `[:trace, result]` で、`result` は `{ term:, type:, whnf:, events: }` Hash です。`events` は既存の構造化イベントの配列なので、呼び出し元で規則別に集計できます。`#trace` は `#check` と同じ表面構文と macro 展開を受け付けます。失敗時はほかの REPL command と同じ `[:error, message]` を返し、次の行を処理できます。

```powershell
"#trace (fun (x : Nat) => x) 9`n#trace fun (x : Nat) x`n#trace 4" | ruby examples/learning_repl.rb
```

二行目は parse error を表示し、三行目は続けて成功します。`#trace` が記録するのは Checker の `infer` と `whnf`、および `whnf` 内の実際に変化した段階です。`#reduce` が再帰的に全体を正規化する経路は記録対象ではありません。
