# C++ 版 `trace` の出力比較

`tools/TraceNative.lean` と `tools/trace_native.cpp` は Lean 4.37.1 の `kernel/trace.h` / `trace.cpp` を直接呼び、Ruby の `MiniLean::Trace` と標準エラー出力、遅延評価回数、例外時の出力、オプションの復元を照合します。

```mermaid
sequenceDiagram
    participant C as C++ scope_trace_env
    participant O as オプション確認
    participant P as 本文
    participant E as 標準エラー出力
    C->>O: クラス用オプションを確認
    alt 無効
        O-->>C: false
        Note over P: 本文は評価しない
    else 有効
        O-->>C: true
        C->>E: [class] 接頭辞
        C->>P: 本文を評価
        P->>E: 本文
        opt 本文が例外を送出
            Note over E: 既に書いた内容を保持
        end
    end
```

Lean の静的ライブラリは `std::__1` 名前空間のシンボルを提供します。LLVM 23.1.3 の libc++ ヘッダーファイルには、生成済み ABI 名前空間の設定が含まれていません。そのまま C++ のトレースヘッダーをコンパイルすると、`std::_LIBCPP_ABI_NAMESPACE` や ABI タグ付きシンボルの参照が未解決になりました。ビルド用スクリプトでは `_LIBCPP_ABI_VERSION=1` と `_LIBCPP_ABI_NAMESPACE=__1` を明示し、インストール済みの静的ライブラリに合わせています。

```powershell
$LeanSourceRoot = 'C:\path\to\lean4-v4.37.1'
$LibcxxInclude = 'C:\path\to\libcxx\include'
./tools/build_trace_native.ps1 -LeanSourceRoot $LeanSourceRoot -LibcxxInclude $LibcxxInclude
ruby tools/trace_native_probe.rb
```

無効な場合は本文が実行されず、有効な場合は `[Trace.demo] visible` が出力されます。有効な設定の中で例外が起きても、書き出した `[Trace.demo] partial` は残ります。入れ子のスコープでは内側の有効設定だけが出力され、外側の無効設定に戻ります。5ケースすべてで、Ruby と Lean の標準エラー出力および遅延評価回数が一致しました。
