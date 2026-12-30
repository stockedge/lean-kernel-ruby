# カーネルトレースの設定と出力

Lean 4.37.1 の `kernel/trace.cpp` は、トレースクラスごとに Boolean オプションを登録します。未指定のクラスは無効です。`checkTraceOption` は `trace.` とクラス名をつないだキーを調べ、値が Boolean ならその値をそのまま返します。明示的な `false` は親の設定を止めます。親からの継承はクラスごとの登録で有効にした場合だけ行われます。

```text
例として使うクラス名: example.class
    │ 登録するオプション
    ▼
trace.example.class = false (既定値)
    │ with_options が有効な Options をこのスレッドに設定
    ├─ false ──▶ メッセージ生成を呼ばない
    └─ true  ──▶ [kernel.defeq] + 本文を標準エラー出力に出す
                  finally/RAII で元の Options に戻す
```

Ruby では `MiniLean::Trace.register_class`、`with_options`、`emit` で同じ動きを使えます。

```ruby
MiniLean::Trace.register_class("example.class")
MiniLean::Trace.with_options("trace.example.class" => true) do
  MiniLean::Trace.emit("example.class") { |out| out << "left == right\n" }
end
```

`emit` のブロックは有効な場合だけ実行されます。出力には `[kernel.defeq] ` が付きます。改行は呼び出し側が本文に書きます。ブロックが例外を投げても、すでに書いた接頭辞と本文は `tout` のデストラクタと同じように出力され、外側のオプションは `ensure` で戻ります。オプションは `Thread.current.thread_variable` に保存するため、別スレッドの設定と混ざりません。

文字列と Symbol はドット区切りのクラス名として使えます。Name の成分を保つ場合は `MiniLean::Names::StructuredName` を渡します。option key には Name の成分境界を保った表記を使い、出力接頭辞には C++ `operator<<(name)` と同じく文字列成分を引用せずに表示します。Lean の継承判定は Name の末尾が文字列成分の場合だけ親へ進み、数値成分で終わる Name は親から継承しません。

`checkTraceOption` 自体は登録済みかを調べません。明示的に設定された未登録の Boolean キーも有効判定に使われます。Boolean 以外の値は `get? Bool` によって設定なしとして扱われます。そのクラスが継承を許可していれば、親の値に進みます。

## 照合結果

`tools/TraceParity.lean` は Lean 4.37.1 の `checkTraceOption` を呼び、`tools/trace_parity_probe.rb` が19判定を Ruby と照合します。既定値、親子の継承、明示的な false、複数階層、Boolean 以外の値、`trace.x` というクラス名、未登録の明示オプション、例外前後の復元が含まれます。

```powershell
ruby tools/trace_parity_probe.rb
ruby -Itest test/trace_test.rb
```

`trace_parity_probe.rb` は有効判定を Lean と照合します。Ruby 回帰テストでは接頭辞、本文の遅延生成、例外時の出力を確認します。さらに [trace_native_probe.rb](trace_native.md) は Lean C++ の `scope_trace_env`、`lean_trace`、`tout` を実行し、標準エラー出力を Ruby と直接照合します。無効時に本文を実行しないこと、有効時の出力、例外時に書き出し済みの内容が残ること、入れ子のオプション復元、構造化 Name の表示と継承境界を検証します。クラスとイベントの一覧は[トレース経路の調査](kernel_trace_inventory.md)を参照してください。

`src/kernel/trace.h` と `trace.cpp` は仕組みを定義していますが、Lean 4.37.1 の `src/kernel` 内には `lean_trace` 呼び出しがありません。呼び出し箇所は IR インタープリターです。そのため Ruby のカーネル処理には新しいトレース点を追加せず、この機能を明示的に使う側が `MiniLean::Trace.emit` を呼びます。
