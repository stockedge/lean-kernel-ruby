# 最小環境での String リテラル

Lean 4.37.1 のカーネルは、文字列リテラルを `String.ofList` と文字のリストに展開して比較します。`String.mk` ではありません。C++ の `string_lit_to_constructor` は Unicode の各コードポイントを `Char.ofNat` に渡し、`List.cons` と `List.nil` でリストを組み立てます。型検査ではリテラルの型として `String` が返ります。比較時の展開は、実際に `String.ofList` が宣言されているか、定義を持つかに左右されます。

```text
"茶🍵"
  │ Unicode scalar values: U+8336, U+1F375
  ▼
String.ofList [Char.ofNat 33590, Char.ofNat 127861]
  │ 宣言済みの定義があれば通常の簡約へ進む
  └─ axiom ならこの呼び出し形で止まる
```

## 試した環境

`tools/StringMinimal.lean` は Lean のカーネル API で、次の6組をそれぞれ型検査してから比較します。

| ケース | 環境 | 期待する定義的等価性 |
| --- | --- | --- |
| 空文字、ASCII、茶と🍵 | `String.ofList : List Char → String` を公理として宣言 | 同じ文字列なら等しい |
| 異なる文字 | 同じ最小環境 | 等しくない |
| 宣言のない `String.ofList` | `String` と中立定数だけ宣言 | リテラルと中立定数は等しくない |
| 間違った型の `String.ofList : Nat → String` | ほかのリスト宣言は存在 | リテラルと `String.ofList 0` は等しくない |

`tools/string_minimal_probe.rb` は、同じ宣言を Ruby 側に作り、公式 Lean の全6行と判定を照合します。実行方法は次のとおりです。

```powershell
ruby tools/string_minimal_probe.rb
ruby -Itest test/string_minimal_kernel_test.rb
ruby -Itest test/utf8_test.rb
```

## 中立値と構造体の η

中身の分からない `unknownText : String` は空文字列リテラルとは等しくありません。一方、String 構造体の二つの射影を `String.ofByteArray` に渡して再構成した値は、元の中立値と両方向で等しくなります。

```text
unknownText
  ├─ .toByteArray ─┐
  └─ .isValidUTF8 ─┴─▶ String.ofByteArray bytes proof
                              │ 構造体の η
                              ▼
                         unknownText
```

この行は `tools/Utf8.lean` の公式カーネル照合にも追加しました。最小環境の比較は6件すべて一致し、neutral String の型一致と η 展開も Lean と Ruby で一致しました。Ruby の文字列比較経路に修正は必要ありませんでした。
