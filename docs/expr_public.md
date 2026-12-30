# 式の構造を調べる操作

`expr.cpp` と `expr.h` の公開操作のうち、式を変換せずに調べる処理を `lib/expr_public.rb` にまとめました。各式タグの判定、`is_atomic`、`is_have`、`is_arrow`、束縛変数の範囲と有無、引数注釈の除去が対象です。等値判定は既存の `Terms.expr_eqv?` と `Terms.expr_equal?` が担当します。

## 式を読む流れ

```text
式の木
 ├─ 種類を見る ─────────── atomic? / have? / arrow?
 ├─ 木を走査する ───────── loose_bvar_range / has_loose_bvar?
 └─ 外側だけ読む ───────── consume_type_annotations

expr_eqv? / expr_equal? ── 構文全体を比較（metadata も比較）
```

束縛変数の範囲は、今いる binder の内側で束縛された番号を除いて計算します。たとえば `pi` の本体にある `var 0` はその `pi` に束縛されます。`var 1` は外側の束縛を指すので、`pi` 全体では範囲 1 です。metadata と projection は本体をたどり、let は型と値を現在の深さ、本体を一段深い位置で調べます。走査は明示的なスタックと共有ノードの記録を使い、深い木で Ruby の呼び出しスタックを使い切らず、同じ部分木を繰り返し展開しません。

`consume_type_annotations` は式の外側が `outParam`、`semiOutParam`、`optParam`、`autoParam` のときだけ、注釈を繰り返し取り除きます。内側の注釈は再帰的に書き換えません。たとえば `List (outParam Nat)` はそのまま返します。

## Lean との確認

次のコマンドで Lean 4.37.1 の式ヘルパーと固定ケースを比較できます。

```sh
ruby tools/expr_public_probe.rb
ruby test/expr_public_test.rb
ruby tools/expr_equality_probe.rb
```

`is_arrow` の開いた式の挙動と `consume_type_annotations` は、Lean の C++ 実装を直接呼ぶ別の確認です。Lean の `Expr.isArrow` は閉じた式を前提にするため、このケースには使いません。次の手順で一時的な実行ファイルを作り、C++ と Ruby の 11 判定を比べます。

```powershell
$LeanSourceRoot = '<Lean 4.37.1 source tree>'
$LibcxxInclude = '<matching libc++ headers>'
./tools/build_expr_public_native.ps1 -LeanSourceRoot $LeanSourceRoot -LibcxxInclude $LibcxxInclude
ruby tools/expr_public_native_probe.rb
```

ネイティブ比較には閉じた arrow、binder に依存する Pi、外側の binder を参照する開いた Pi、非 Pi を含めています。注釈の比較では四種類の注釈、連続した外側注釈、内側だけの注釈、未知の定数を確認します。Ruby テストでは深さ 20,000 の式と共有部分木を持つ DAG も走査し、深い再帰と共有ノードの再展開を避けることを確認します。
