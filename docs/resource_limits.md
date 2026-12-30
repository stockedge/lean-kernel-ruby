# 資源制限

[実装と検査の対応表](coverage.md) ｜ [資源テスト](../test/resource_memory_test.rb)

Lean 4.37.1 の runtime `check_system` はスタック、メモリ、キャンセル、heartbeat の順に検査する。型検査器ではそれより前に `scope_rec_depth` が深さを増やし、超過時は `check_system` に入らず失敗する。memory の実測は `check_system` 呼び出し200回ごとに行い、ピークRSSが0より大きく上限未満なら続行する。それ以外は現在RSSを見て、0または上限未満なら続行し、上限と同値以上なら `excessiveMemory` を返す。

Ruby の `with_limits(max_memory:)` と `add_decl_core(max_memory:)` は同じ順序、200回間隔、バイト単位、USize変換を使う。後者は検査範囲を一つの宣言に限る教材用引数で、公式の `addDeclCore` にはありません。Leanの制限はruntime全体の設定です。既定値0は無制限。既定の計測器はWindowsではPSAPIのWorkingSet/PeakWorkingSet、Linuxでは `/proc/self/status` のVmRSS/VmHWM、macOSでは `ps` のRSSを読む。Linux/Windowsはピーク値を取り、macOSの標準計測器は現在RSSをピークの代わりにも使う。OS値の取得ができない場合は `[0, 0]` を返し、Leanと同じくそのサンプルでは例外を出さない。テストでは注入した `[peak_bytes, current_bytes]` を使い、実メモリを確保せずに閾値と優先順を確認する。

公式probeはC++の公開 `set_max_memory` をLeanの `BaseIO` 外部関数に結び、実際の `addDeclCore` の直前に1 MiB上限を設定する。短い型と300段のメタデータ型を登録し、Ruby probeも同じ1 MiB上限と実RSSを使う。C++ wrapper は次の手順でビルドし、probeを単独実行する。

```powershell
$leanSrc = "$env:TEMP/lean4-v4.37.1-typechecker-src"
$libcxx = "$env:TEMP/llvm-23.1.3-libcxx-headers/libcxx/include"
powershell -File tools/build_resource_memory_native.ps1 -LeanSourceRoot $leanSrc -LibcxxInclude $libcxx
ruby tools/resource_memory_probe.rb
ruby -Itest test/resource_memory_test.rb
```

```mermaid
flowchart TD
  A[再帰ガードを増やす] --> B{深さ上限超過}
  B -->|はい| C[deepRecursion]
  B -->|いいえ| D[stack確認]
  D --> E{200回目のmemory checkか}
  E -->|はい| F{RSSが上限以上}
  E -->|いいえ| G[キャンセル確認]
  F -->|はい| H[excessiveMemory]
  F -->|いいえ| G
  G -->|要求あり| I[interrupted]
  G -->|なし| J[heartbeatを加算]
  J --> K{heartbeatが上限超過}
  K -->|はい| L[deterministicTimeout]
  K -->|いいえ| M[処理を続ける]
```
