# replay の進捗ログを読む

`tools/replay_progress.rb` は既存の monolithic `--all` replay の `progress.jsonl` と `replay.json` を読み取り、declared export の範囲に対して結果を監査します。replay を起動せず、既存ファイルも変更しません。宣言一覧と kind 別 status の期待値には `ModuleReplay` の読み込み・検証 API を使います。

```powershell
ruby tools/replay_progress.rb `
  --from-export="../upstream/tmp/Init.Prelude/modules.jsonl" `
  --target=Init.Prelude `
  --progress="tmp/replay-existing/Init.Prelude/progress.jsonl" `
  --live
```

`--progress` を省くと `tmp/replay-existing/<target>/progress.jsonl` を読みます。monolithic replay の出力と同じ directory にある `replay.json` も terminal audit に使います。`--result=PATH` で別の result ファイルを指定できます。

## 進捗と完了の違い

JSONL の各行は `["宣言名", "status", ...詳細]` です。`checked` は実際に検査した宣言、`assumed` は公理として扱った宣言、`generated` は生成した constructor / recursor、`primitive` は primitive として扱った宣言です。後三者を `checked` 件数へ混ぜず、別々の名前と件数で表示します。`failed` と `blocked` は詳細も保持します。

```mermaid
flowchart TD
  A["progress.jsonl の各行を解析"] --> B["export の全宣言名・kind と照合"]
  B --> C["missing / duplicate / invalid / failed / blocked を分類"]
  C --> D["progressComplete: 全名に有効な outcome がある"]
  D --> E{"fresh な replay.json が同じ outcome を持つ？"}
  E -->|いいえ| F["replayRecordsConsistent: false"]
  E -->|はい、全 status が成功| G["replayRecordsConsistent: true"]
```

`progressComplete` は全宣言に有効な outcome 行があることだけを表します。`failed` や `blocked` があっても、各失敗 outcome が形式上正しければ true になり得ます。`replayRecordsConsistent` は、期待名が一度ずつ記録され、status と detail が kind に合い、`replay.json` の mtime が progress 以上で同じ outcome を持ち、全 outcome が成功 status の場合に true になります。等しい mtime は許容します。ファイル時刻だけで厳密な書き込み順を証明できないため、outcome の完全一致も確認します。この値が示すのは二つの記録の整合性だけです。replay プロセスの終了コードや、別の監査 gate の通過は示しません。

`--live` は最後の改行がまだない JSONL tail を未完成として読み飛ばし、`replayRecordsConsistent` を常に false にします。tail は UTF-8 decode 前に切り落とすため、書き込みが文字の途中で止まっても、改行までに完結した行は通常どおり検査します。完結行の不正 UTF-8 は拒否します。terminal モードでは JSONL の最後に改行が必要です。各行は宣言名と outcome tuple だけを持ち、status/detail に余分な要素があれば拒否します。重複名、未知名、不正 JSON、kind に合わない status は `invalidRows` / `duplicates` に出し、missing 名も別に返します。JSON object 内の重複 key も拒否します。

## result-only の確認

progress が欠けている場合でも、`terminalResult.valid` は `replay.json` 単体を export に照らして検査した結果です。これは progress との一致を意味しません。たとえば `Init.Data.List.Basic` の保存済み資料では result に 6199 宣言、progress に 6197 行があり、progress にだけ欠けているのは次の二つでした。

```text
_private.Init.Prelude.0.Lean.Syntax.getHeadInfo?.loop._unsafe_rec
_private.Init.Prelude.0.Lean.Syntax.getTailPos?._unsafe_rec
```

この差は inductive family のインストールが `@results` に関連宣言も登録する一方、それらの後続 `visit` は cache hit で progress callback を呼ばなかったためです。結果を登録する箇所から callback を呼ぶようにし、通常の `visit` callback は同じ宣言を二重記録しないようにしました。古いログの欠落行は後から補いません。`terminalResult.valid` と `replayRecordsConsistent: false` を別々に読み、progress の欠落を result だけで埋めないでください。

## 練習

1. `--live` を付けたまま進捗を数回読み、`ignoredIncompleteTail` が true になる場合に最後の行を outcome として数えないことを確認します。
2. `counts.checked` と `assumedNames` / `generatedNames` を比べ、生成宣言や公理が検査済み定理の件数に入らないことを確かめます。
3. `failed` と `blocked` の詳細を読みます。blocked 宣言がどの依存先のどの失敗 status によって止まったかを追います。
4. 全行があり `progressComplete` が true でも、`replay.json` がない場合は `replayRecordsConsistent` が false である理由を説明してください。

これは監査用の読み取りレポートです。progress と result は署名付きではないため、両方を同時に改変した記録の真正性は証明しません。対象 artifact の読み込み検証と status / detail の型別検査は行います。

```sh
ruby -Itest test/replay_progress_test.rb
```
