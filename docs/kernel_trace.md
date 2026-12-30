# カーネルトレースの設定と出力

Lean 4.37.1 の `kernel/trace.cpp` は、トレースクラスごとに Boolean オプションを登録します。未指定のクラスは無効です。`checkTraceOption` は `trace.` とクラス名をつないだキーを調べ、値が Boolean ならその値をそのまま返します。明示的な `false` は親の設定を止めます。親からの継承はクラスごとの登録で有効にした場合だけ行われます。

```text
クラス名: kernel.defeq
    │ 登録するオプション
    ▼
trace.kernel.defeq = false (既定値)
    │ with_options が有効な Options をこのスレッドに設定
    ├─ false ──▶ メッセージ生成を呼ばない
    └─ true  ──▶ [kernel.defeq] + 本文を stderr に出す
                  finally/RAII で元の Options に戻す
```

Ruby では `MiniLean::Trace.register_class`、`with_options`、`emit` で同じ動きを使えます。

```ruby
MiniLean::Trace.register_class("kernel.defeq")
MiniLean::Trace.with_options("trace.kernel.defeq" => true) do
  MiniLean::Trace.emit("kernel.defeq") { |out| out << "left == right\n" }
end
```

`emit` のブロックは有効な場合だけ実行されます。出力には `[kernel.defeq] ` が付きます。改行は呼び出し側が本文に書きます。ブロックが例外を投げても、すでに書いた接頭辞と本文は `tout` のデストラクタと同じように出力され、外側のオプションは `ensure` で戻ります。オプションは `Thread.current.thread_variable` に保存するため、別スレッドの設定と混ざりません。

クラス名は文字列のまま扱います。クラス名そのものが `trace.x` なら、Lean と同じく設定キーは `trace.trace.x` です。また `checkTraceOption` 自体は登録済みかを調べません。明示的に設定された未登録の Boolean キーも有効判定に使われます。Boolean 以外の値は `get? Bool` によって設定なしとして扱われます。そのクラスが継承を許可していれば、親の値に進みます。

## 照合結果

`tools/TraceParity.lean` は Lean 4.37.1 の `checkTraceOption` を呼び、`tools/trace_parity_probe.rb` が19判定を Ruby と照合します。既定値、親子の継承、明示的な false、複数階層、Boolean 以外の値、`trace.x` というクラス名、未登録の明示オプション、例外前後の復元が含まれます。

```powershell
ruby tools/trace_parity_probe.rb
ruby -Itest test/trace_test.rb
```

`src/kernel/trace.h` と `trace.cpp` は仕組みを定義していますが、Lean 4.37.1 の `src/kernel` 内には `lean_trace` 呼び出しがありません。呼び出し箇所は IR インタープリターです。そのため Ruby のカーネル処理には新しいトレース点を追加せず、この機能を明示的に使う側が `MiniLean::Trace.emit` を呼びます。
