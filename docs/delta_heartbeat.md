# 宣言検査中の循環展開とheartbeat

Lean 4.37.1 の宣言検査では、partial な自己循環を型変換で展開し続けると、明示したheartbeat上限を超えた時点で `deterministicTimeout` になります。Ruby版も上限が指定された検査中は、構文上の循環を見つけただけで先に `deepRecursion` を返さず、heartbeatで停止します。

上限を指定しない通常の簡約には、Ruby側の循環検出を残します。無制限の設定で無限展開しないためです。`USize` の最大値はheartbeatカウンターの周回で停止判定に届かないため、有限の上限として扱いません。

```mermaid
flowchart TD
  A[定義を簡約] --> B{明示的な有限heartbeat上限?}
  B -->|はい| C[循環ガードを抑え heartbeat を数える]
  C --> D{上限を超過?}
  D -->|はい| E[deterministicTimeout]
  D -->|いいえ| A
  B -->|いいえ| F{構文上の循環を検出?}
  F -->|はい| G[deepRecursionで早期停止]
  F -->|いいえ| A
```

`max_heartbeats` は公式との同じ計数単位ではありません。Ruby側で比較しているのはRuby処理ステップ数です。比較probeは各ケースを `.dedicated` タスクで実行し、公式のスレッドheartbeatがケース間で累積しないようにしています。Ruby側probeもケースごとに別スレッドで実行します。

```powershell
ruby tools/delta_heartbeat_probe.rb
ruby -Itest test/delta_heartbeat_test.rb
```

公式probeでは、有限aliasとpartial/unsafe自己循環の初回登録が `ok`、登録済み循環を型変換で使うと両方 `deterministicTimeout` になることを確認しました。無制限時の早期循環停止と `USize` 境界はRuby単独テストで確認します。
