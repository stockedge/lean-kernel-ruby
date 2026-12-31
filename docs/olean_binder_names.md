# OLean 式交換で束縛名を保つ

Ruby の式配列では、binder name を省略すると Lean の `Name.anonymous` を表します。文字列 `"_"` は別の `Name.str Name.anonymous "_"` です。OLean 用の式表では名前を成分配列へ変換し、匿名名は空配列 `[]`、アンダースコア名は `["_"]` として保存します。

Ruby から Lean へ渡す式表では、`Names::StructuredName` を表示文字列へ変換せず、各成分の文字列・数値をそのまま出力します。これにより `Name.str .anonymous "a.b"` と `Name.str (Name.str .anonymous "a") "b"`、また文字列成分 `"2"` と数値成分 `2` を区別します。Lean 側の `nameOf` が同じ配列を再構成します。

String 形の binder name は、読み取った成分列を `StructuredName#to_s` で再出力した結果が元文字列と一致するときだけ canonical wire string とみなします。`a..b`、空文字、`.`、`002` のように parser が区切りや数値表記を畳み込む非canonical文字列は、元の文字列を一つの Name 成分として書き出します。

Lean から Ruby への既存 export は `exportName` の文字列形式を保ちます。`Signature` はこの形式で匿名名を表す `[anonymous]` だけを匿名名として復元し、従来の式表 schema は変更しません。その他の名前文字列は、引用された成分境界を含む export 表記のまま残ります。

Ruby の厳密比較は有効な binder name のみを `Names.components` で正規化するため、再読込後の `String` と元の `StructuredName` も Lean の同じ `Name` 成分なら一致します。数値成分と数字の文字列、階層名とドットを含む単一成分、匿名名と文字列 `_` は別のままです。

```mermaid
flowchart LR
  A[省略されたRuby binder] -->|[]| N[Lean Name.anonymous]
  U[文字列 "_"] -->|["_"]| S[Lean Name.str anonymous "_"]
  D[構造化名 a.b 一成分] -->|["a.b"]| Q[Lean Name.str anonymous "a.b"]
  H[構造化名 a / b 二成分] -->|["a", "b"]| P[Lean Name.str (Name.str anonymous "a") "b"]
  N --> R[.olean 保存・読込]
  S --> R
  Q --> R
  P --> R
```

回帰テストは Ruby の式表エンコーダーが出す成分配列を確認します。`tools/Olean.lean` の `nameRoundTrip` guards は匿名名、`"_"`、ドットを含む成分、階層名、数字の文字列、数値成分を Lean 側で往復確認します。

```powershell
ruby -Itest test/olean_test.rb --name '/expression_export_preserves/'
```
