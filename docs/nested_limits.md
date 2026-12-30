# ネストしたリソース上限

Lean 4.37.1 の `scope_max_heartbeat` は `g_max_heartbeat` の閾値だけを一時変更します。`interrupt.cpp` の `g_heartbeat` は reset されず、内側の scope でも累積します。内側の小さい上限は、その時点までの累積値に対して判定されます。Ruby の `with_limits` もネスト時に同じ `Budget::Counter` を共有し、各 scope は自分の再帰深度と heartbeat 閾値を持つようにしています。

```mermaid
sequenceDiagram
    participant O as 外側 scope 上限3
    participant C as 共有 heartbeat counter
    participant I as 内側 scope 上限1
    O->>C: tick 1
    O->>I: 内側 scope 開始
    I->>C: tick 2
    C-->>I: 2 > 1、timeout
    I-->>O: scope を復元
    O->>C: tick 3
    C-->>O: 3 <= 3、続行
    O->>C: tick 4
    C-->>O: 4 > 3、timeout
```

`test/nested_budget_test.rb` は、内側 scope が heartbeat をゼロから数え直さないこと、内側 scope の再帰深度は 0 から始まり復帰時に外側の深度へ戻ることを確認します。これは `runtime/interrupt.cpp` の `scope_max_heartbeat` が閾値だけを差し替え、`scope_max_rec_depth` が再帰深度を新たに 0 に設定する実装に対応します。

```powershell
ruby test/nested_budget_test.rb
```
