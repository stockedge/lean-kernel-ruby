# 計算予算を使い切っても返せる式

`whnf` は式の外側を見て、計算できるところまで進めます。
型検査とは異なる問いを扱うので、未解決のメタ変数 `?m` も観察できます。
たとえば `?m` の型をカーネルに尋ねるとエラーになりますが、
`?m` を弱頭簡約すると `?m` がそのまま返ります。

## Ruby で確かめる

リポジトリの直下から次のコードを実行します。
`steps` はこのブロックで消費したハートビート数です。

```ruby
require_relative "lib/checker"
include MiniLean::Terms

checker = MiniLean::Checker.new
hole = ["mvar", :hole]
checker.with_limits do |budget|
  p checker.kernel_whnf(["mdata", {}, hole]) # ["mvar", :hole]
  p budget.steps                             # 0
  p checker.kernel_whnf(lam(sort(0), var(0)))
  p budget.steps                             # 1
end
```

ラムダ式も形は変わりません。では、なぜ 1 回分の差がつくのでしょうか。
[whnf の入口](../lib/reduction.rb) と [予算の検査](../lib/resources.rb) を順に見ると、
カウンタが増えるのは簡約に成功したときではなく、内部処理に入るときだと分かります。

```mermaid
flowchart TD
  W["whnf の入口"] --> M{"外側が注釈か"}
  M -->|はい| U["注釈を外す"] --> M
  M -->|いいえ| Q{"外側だけで停止を決められるか"}
  Q -->|"メタ変数、Sort、生の数値など"| R["そのまま返す"]
  Q -->|"ラムダ式、関数適用など"| C{"キャッシュにあるか"}
  C -->|はい| H["保存した結果を返す"]
  C -->|いいえ| B["whnf_core に入り予算を検査"]
  B -->|上限超過| T["deterministicTimeout"]
  B -->|予算内| S["式の種類ごとの処理"]
```

## 同じ 3 でも違う理由

Lean の `.lit (.natVal 3)` は生の数値です。Ruby では `nat(3)` です。
一方、Lean の `mkNatLit 3` は `OfNat.ofNat` に型、数値、インスタンスを渡す関数適用です。
外側が適用なので、後者は内部処理に入ります。

| 予算を消費した後の最初の照会 | 観察した式 |
|---|---|
| 注釈を除いた式を返す | メタ変数、注釈付きメタ変数、Sort、Π、束縛変数、値のない自由変数、生の数値、文字列 |
| タイムアウト | OfNat の適用、ラムダ式、β 簡約できる適用、定数、let、射影 |

[Lean 側の試験](../tools/WhnfBudget.lean) は独立したプロセスで先に β 簡約を行い、
使用済みのカウンタに対して上限を 1 に設定します。0 は無制限を意味します。
[Ruby 側](../tools/diagnostic_probe.rb) は使用済み 1、上限 1 の専用カウンタを渡します。
この比較で分かるのは各式が次の予算検査に到達するかどうかです。
複雑な式を最後まで計算した場合の総消費量は別途測る必要があります。

```sh
ruby -r ./tools/diagnostic_probe -e 'DiagnosticProbe.compare_whnf_budget'
```
