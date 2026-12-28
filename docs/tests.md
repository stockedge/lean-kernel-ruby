# 公式テストを Ruby で再検査する

[実装ガイド](guide.md) ・ [実行スクリプト](../tools/upstream.rb) ・ [変換コード](../tools/Export.lean)

Ruby、curl、elan で管理した Lean 4.37.1 を用意し、リポジトリ直下で実行します。

```sh
elan toolchain install leanprover/lean4:v4.37.1
ruby tools/upstream.rb
```

初回は [Lean 4 の tests/elab](https://github.com/leanprover/lean4/tree/6be762c4573d467cf3159beda61a8e74cc269a36/tests/elab) から6ファイルを tmp に取得します。再実行時も SHA-256 を照合します。ハッシュが一致しない場合は停止します。ローカルで修正したファイルがあれば別の場所に保存してから、該当するキャッシュを取り除いて再取得してください。

| ファイル | 使う箇所 | Ruby が確認すること |
|---|---|---|
| inductive1.lean | L1 と L2 と各コンストラクタ | Ruby が生成した再帰子2個の型と公式の型を比較 |
| kernel1.lean | a1〜a3 と期待値2件 | 100 + 100 は 200 と等しく、20 と異なる |
| kernel2.lean | c1、c2 と期待値1件 | 30000000000 + 10000000000 は 40000000000 と等しい |
| eta.lean | aux1〜aux5 | 関数定義5個の型。上流の η 変換ログは比較しない |
| etaFirst.lean | ソース全体 | tst2〜tst10 の9証明。p と pAdd は公理 |
| proofIrrelFVar.lean | ソース全体 | ex の宇宙変数を 0、1 に具体化した2証明 |

## どこまでを誰が検査するか

```mermaid
flowchart TD
  F["固定コミットのファイル"] --> H["SHA-256 を確認"]
  H --> S["選んだソースと出力処理を tmp/Run.lean に結合"]
  S --> L["Lean.CoreM を読み込み Lean で処理"]
  L --> J["名前・型・本体を JSON に出力"]
  J --> T["Ruby が Nat の数値表記と加算辞書を変換"]
  T --> K["declare が本体から型を再推論"]
  K --> R["定義10件と証明11件を検査"]
  H --> E["元コメントから期待値3件を抽出"]
  R --> C["Ruby の等価判定と照合"]
  E --> C
```

Lean は構文解析、暗黙引数の補完、証明項生成を担当し、Lean 自身も宣言を検査します。Ruby には判定結果を渡さず、項の木と期待する型を渡します。たとえば a1 の本体は数値 200 に前計算せず、二つの 100 を加える式として渡します。

`translate` は特定の辞書を伴う OfNat.ofNat を数値へ、Add.add と HAdd.hAdd を Nat.add へ、Nat 専用の HPow.hPow を Nat.pow へ変換します。定数の一般的な展開や型クラス探索は行いません。Lean のメタデータや束縛名も捨てます。これらの変換、Prelude の公理、入力の整形式性を信頼しています。

### 実行結果の読み方

| 出力 | 件数 | 条件 |
|---|---:|---|
| signature | 17 | 標準定数の宇宙変数をすべて 1 にして型を比較 |
| matched | 2 | L1.rec と L2.rec の宇宙変数をすべて 0 にして型を比較 |
| upstream checked | 21 | 公式テスト由来の定義10件と証明項11件 |
| upstream assumed | 2 | 型だけを登録した p と pAdd |
| lesson checked | 14 | [教材用の宣言](../tools/Cases.lean)13件と Lean が作った補助証明1件 |

signature では Quot、Quot.mk、Quot.lift、Quot.ind、Quot.sound、Eq、Eq.refl、Eq.rec、Nat.rec、Subtype、Subtype.mk、Subtype.val、Subtype.property、List、List.cons、List.rec、Bool.rec を比較します。同じ宇宙レベルを使う具体例なので、複数のレベル変数の入れ替わりまでは検出できません。

matched では具体化した L1 と L2 を Ruby で再登録します。型名やコンストラクタ名に付いた固定のレベル引数を外し、Ruby 側に残す再帰子の結果レベルを 0 にします。比較するのは再帰子の型です。計算は別に [Ruby のテスト](../test/extended_test.rb) で確認します。

最後に次の3行が出ます。

```text
a1 =?= a2 -> true
a1 =?= a3 -> false
c1 =?= c2 -> true
```

これは選択した宣言の再検査です。上流のテストスイート全体の合格率は測定していません。たとえば kernel2 の部分関数、文字列や文字の評価は対象外です。再帰子の計算と拒否例は [Ruby 単体テスト](../test/all.rb) で補います。

## 実験の注意点

`whnf` と `equal_terms?` は型検査済みの項を前提にします。検査の入口には閉じた型と本体を渡す `declare` を使います。公開 API の配列は登録後に変更しないでください。大きな再帰の制限や悪意ある入力への防御はありません。
