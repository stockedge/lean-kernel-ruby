# Lean 4.37.1 のトレース経路とクラス

## カーネル層

`src/kernel/trace.h` と `trace.cpp` はトレースの共通機構を定義します。`register_trace_class` は既定値が `false` の Boolean option を登録し、`scope_trace_env` は現在のスレッドに使う options を一時的に切り替えます。`lean_trace` はクラスが有効なときだけ本文を実行し、`tclass` が接頭辞を書きます。`tout` の破棄時に、蓄積した文字列が標準エラー出力へ送られます。

```mermaid
flowchart TD
  A[trace class の Name] --> B[trace.Name の Boolean option]
  C[scope_trace_env] --> D[スレッド内の options を差し替え]
  D --> E{クラスが有効か}
  E -->|いいえ| F[本文を実行しない]
  E -->|はい| G[lean_trace の本文を実行]
  G --> H[tclass が Name を表示]
  G --> I[tout が本文をためる]
  H --> J[tout の破棄時に stderr へ出力]
  I --> J
  D --> K[スコープを抜けると元の options に戻す]
```

Lean 4.37.1 の `src/kernel` には、独自の `register_trace_class` 呼び出しも `lean_trace` の呼び出しもありません。したがって、カーネル層のクラス名・イベント一覧は空です。カーネルにトレース点がないことと、共通機構が Ruby にあることを分けて扱います。

| 公式ソース | 登録されるクラス | 出力イベント |
|---|---|---|
| [`kernel/trace.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/trace.cpp)、[`kernel/trace.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/trace.h) | なし。登録関数とクラス判定関数を定義するだけ。 | なし。`lean_trace` のマクロ定義はあるが、カーネル内で呼び出されない。 |
| [`library/ir_interpreter.cpp`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/library/ir_interpreter.cpp#L745-L775)、[呼び出しと登録](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/library/ir_interpreter.cpp#L904-L920)、[初期化](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/library/ir_interpreter.cpp#L1391-L1396) | `interpreter.call` と `interpreter.step`。いずれも `DEBUG_CODE` 内。 | `call`: 関数呼び出し時の関数名と引数、戻り時の値。`step`: 関数本体の先頭式、ローカル変数への代入。IR interpreter の実行時イベントで、Ruby カーネルには対応する interpreter がない。 |

## Ruby 側の確認範囲

`MiniLean::Trace` は共通機構の対応です。登録済みクラスだけで有効判定を制限せず、Lean と同じく Boolean option と継承登録から有効性を決めます。Lean の `checkTraceOption` は現在の option 名が文字列成分のときだけ親へ進みます。末尾が数値成分の Name は、親の option が有効でも継承しません。[判定実装](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Util/Trace.lean#L105-L116)。`StructuredName` を渡した場合、option key は Name の構造を保つ表示で組み立て、出力接頭辞は C++ `operator<<(name)` に合わせて各成分をドットで連結します。C++ の表示は `Name` の文字列成分を引用せず、そのまま出力します。[名前の表示実装](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/util/name.cpp#L27-L53)。

- [`trace_parity_probe.rb`](../tools/trace_parity_probe.rb) は Lean 4.37.1 の `checkTraceOption` と19判定を比較します。
- [`trace_native_probe.rb`](../tools/trace_native_probe.rb) は C++ `scope_trace_env` / `lean_trace` / `tout` と Ruby を直接比較し、無効時の遅延、通常出力、例外時の部分出力、入れ子設定の復元、文字列成分と数値成分を持つクラス名、文字列成分の親からの継承と数値成分で継承しない境界を確認します。
- [`trace_test.rb`](../test/trace_test.rb) は Ruby API の構造化 Name 表示とスレッド別 options の回帰を確認します。

この比較で IR interpreter の実際の `interpreter.call` / `interpreter.step` payload は再現しません。Ruby 側には IR interpreter がなく、ネイティブ probe は共通 trace 機構の出力・有効判定だけを照合しています。
