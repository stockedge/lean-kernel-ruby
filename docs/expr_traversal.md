# 式の置換と走査

`lib/terms.rb` は Lean 4.37.1 の式走査に合わせ、置換、抽象化、検索、部分式の列挙を提供します。`instantiate` と `instantiateRev` では代入配列の向きが異なります。`instantiateRange` / `instantiateRevRange` は指定区間だけを使い、束縛の内側に挿入される式をその深さ分だけ持ち上げます。`abstractRange` は先頭から指定個数までの自由変数とメタ変数を束縛変数へ変換します。

```mermaid
flowchart TD
    A[式の根] --> B{操作}
    B -->|instantiate| C[対象の de Bruijn 変数を選択]
    C --> D[挿入式を束縛深さだけ shift]
    B -->|abstract| E[自由変数・メタ変数を検索]
    E --> F[外側から内側の順で BVar に変換]
    B -->|replace| G[現在ノードに置換があるか]
    G -->|あり| H[ノードを差し替えて子を走査しない]
    G -->|なし| I[子を深さ付きで走査]
    B -->|find / for_each| J[先行順に子を走査]
    J --> K[共有ノードを pointer / 深さで重複回避]
```

Lean の `find?` は適用の途中の部分式も訪ねます。`findExt?` はそれらを飛ばし、訪問者が `.done` を返したノードの子にも進みません。`replace` は callback が式を返した時点でそのノードの子を走査せず、nil を返した場合だけ子を調べます。`for_each` の深さ付き版は同じ共有ノードでも束縛深さが異なれば別に訪問します。定数と BVar は常に個々の出現として訪問し、その他の共有ノードはキャッシュします。

`tools/TraversalParity.lean` は公式 Lean API の直接プローブです。`tools/traversal_native.cpp` は C++ `for_each` overload の深さ・共有ノード規則も計測します。Ruby 側の比較は次で実行できます。

```powershell
.\tools\build_traversal_native.ps1 -LeanSourceRoot $leanSourceRoot -LibcxxInclude $libcxxInclude
ruby test/expr_traversal_test.rb
ruby tools/traversal_parity_probe.rb
```

`$leanSourceRoot` には Lean 4.37.1 のソースルートを、`$libcxxInclude` には同じツールチェーンに対応する libc++ の `include` ディレクトリを指定します。ネイティブ実行ファイルは `tmp/traversal_native.exe` に作られます。

直接比較では、範囲付き代入、reverse 代入、束縛内の shift、重複を含む抽象化、置換時の枝刈り、`find?` と `findExt?` の部分適用差、`.done` の枝刈り、共有ノードと深さの異なる走査を全16ケースで照合します。さらにネイティブ側は各訪問を式種別と束縛深さの1バイトで順に符号化し、部分適用を含む式と同じ開いた変数が異なる束縛深さに現れる式について、訪問順をRubyと直接比較します。
