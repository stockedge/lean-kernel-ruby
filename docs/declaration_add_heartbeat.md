# 宣言登録時の heartbeat とキャンセル

Lean 4.37.1 の `lean_add_decl` は上限とキャンセルトークンをスコープに設定し、`environment::add` に宣言を渡します。Ruby の `add_decl_core` も宣言検査の全体を同じ上限スコープに置きます。検査の途中で heartbeat 上限に達すれば、その時点で `deterministicTimeout` になります。上限 `0` は無制限です。

検査順序も結果に影響します。型に束縛先のない変数がある宣言や既存名と重複する宣言は、型検査が始まる前に拒否されます。そのため、キャンセル済みでもこれらは `interrupted` ではなく通常の kernel error になります。正しい宣言では `check_system` がキャンセルを確認し、`interrupted` を返します。

## 直接比較

`tools/DeclarationAddNative.lean` は Lean の `Kernel.Environment.addDeclCore` が呼ぶものと同じ C++ `environment::add` API に、heartbeat 上限とキャンセルトークンを設定して呼び出します。各行の直前で heartbeat カウンターをゼロに戻し、結果を Ruby の `add_decl_core` と比較します。検査対象は公理、定理、不透明宣言、定義、部分相互定義、帰納型、および不正な型・本体です。

```powershell
$leanRoot = 'C:\Users\issei\AppData\Local\Temp\lean4-v4.37.1-typechecker-src'
$libcxx = 'C:\Users\issei\AppData\Local\Temp\llvm-23.1.3-libcxx-headers\libcxx\include'
powershell -ExecutionPolicy Bypass -File tools/build_declaration_add_native.ps1 `
  -LeanSourceRoot $leanRoot -LibcxxInclude $libcxx
ruby tools/declaration_add_probe.rb
ruby test/declaration_add_placement_test.rb
```

上限 `0..32` を9種類の宣言で試し、キャンセルの3種類を加えた計300行はすべて公式 API と Ruby で一致します。代表的な境界は次の通りです。

| 宣言 | 最小成功または失敗境界 |
| --- | --- |
| `Sort 0` 型の公理 | 上限 1 で成功 |
| 関数型の公理 | 2 で timeout、3 で成功 |
| 有効な定理 | 19 で timeout、20 で成功 |
| 有効な帰納型 | 26 で timeout、27 で成功 |
| 型が `Nat` で本体が `Sort 0` の定義 | 9 で timeout、10 で kernel error |

最後の行は、低い上限では不正な本体の検査がエラー判定に届く前に heartbeat が尽きることを示します。上限 0 では同じ宣言が kernel error になります。キャンセル済みの正しい公理は interrupted、自由変数を含む型や重複名の公理は先行する検査で error になりました。
