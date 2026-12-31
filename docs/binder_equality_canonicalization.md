# 束縛名と既定値の構文比較

Lean の式ノードには常に binder name と let の nondep flag があります。Ruby の短い配列表現では、ラムダ・Πの省略形は `Name.anonymous` と `.default`、4要素 let は `Name.anonymous` と `false` を表します。let の5要素形は `false` を省略した表現です。厳密比較はこれらの既定値を展開してから比較するため、同じ名前の5要素 let と6要素 let（最後が `false`）は等しくなります。

文字列 `"_"` は `Name.str Name.anonymous "_"` という名前です。`Name.anonymous` と同じ名前ではありません。alpha 比較はラムダ・Π・let の binder name を見ませんが、厳密比較と budgeted strict equality は名前の違いを保ちます。

```mermaid
flowchart TD
  R[短いRuby表現] --> N[Terms.strict_parts]
  N -->|let名 x、5要素| F[let x ... false]
  N -->|let名 x、6要素 false| F
  N -->|省略名| A[Name.anonymous]
  A --> S[厳密比較では名前を保持]
  U[文字列 "_"] --> D[Name.str anonymous "_"]
  S --> C{名前を比べる?}
  D --> C
  C -->|strict| E[異なる名前なので false]
  C -->|alpha| T[名前を外して比較]
```

`ExprHash` は公式実装と同様に binder name をハッシュへ含めません。ハッシュ一致の後に strict comparator が名前を検査するため、匿名名と `"_"` の衝突は誤った等価判定になりません。Heartbeat accounting は binder 比較ノードを一度数え、子の比較後に名前の違いで終了します。budgeted equality も同じ正規化済み名前を比較します。

OLean の従来 export は `Name` を表示文字列で運びます。strict / budgeted 比較は binder name だけを `Names.components` で読み、再び同じ canonical wire string になる場合に `StructuredName` と同じ成分列へ正規化します。`a.b` は階層名、`«a.b»` はドットを含む単一成分、`2` は数値成分、`«2»` は文字列成分として比較します。`a..b`、空文字、`.`、`002`、不要な `«a»` のような非canonical文字列は元の値を保ち、別名へまとめません。メタデータや不正な binder 値にはこの変換を行いません。

確認コマンド:

```powershell
ruby tools/expr_equality_probe.rb
ruby -Itest test/expr_equality_test.rb --name '/strict_and_budgeted|public_expr_equality|alpha_let_keys/'
```
