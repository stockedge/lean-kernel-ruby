# 局所文脈と自由変数

Lean の LocalContext は、表示名とは別に FVarId で局所変数を識別します。同じ表示名 x を持つ二つの変数も、異なる ID なら別の仮定です。匿名名や内部名も同じ規則で扱います。Ruby の検査用文脈も fvar の ID をキーにして型と値を保持します。

公式には二つの関連 API があります。[カーネルの local_ctx](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/local_ctx.h) は宣言を追加し、自由変数の内部名から宣言を見つけ、mk_lambda / mk_pi を作る C++ 側の窓口です。[Lean.LocalContext](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/LocalContext.lean) は FVarId の検索表と挿入順の位置配列を持ち、erase 後の空き位置を扱います。Ruby の Context::LocalContext は後者に対応し、in_local_context で検査用環境へ渡せます。

局所宣言の型と値は、その宣言を追加する直前の文脈に対して解釈されます。したがって、後続の型や値は先行する自由変数を参照できます。let 宣言は型と値を持ち、`nondep` フラグが立っていてもカーネルの `whnf` は保存済みの値を簡約に使います。

```mermaid
flowchart TD
    A[局所宣言を追加] --> B{宣言の種類}
    B -->|仮定| C[型を現在の文脈で解釈]
    B -->|let| D[型と値を現在の文脈で解釈]
    C --> E[FVarId で登録]
    D --> E
    E --> F[後続の型・値から参照]
    E --> G[whnf は let 値を展開]
    H[表示名が同じ] --> I{FVarId も同じ?}
    I -->|いいえ| J[別の局所変数]
    I -->|はい| K[同じ局所変数]
```

## 削除後の slot と index

numIndices は現在登録されている宣言数ではなく、位置配列の長さです。途中の宣言を消すと空き位置が残り、後から追加した宣言は末尾の新しい番号を受け取ります。末尾から消す場合は、連続した空き位置も末尾から詰めます。

```mermaid
flowchart LR
  A[追加 x・y・z] --> B[位置 0: x]
  A --> C[位置 1: y]
  A --> D[位置 2: z]
  C --> E[y を erase]
  E --> F[位置 1 は空いたまま]
  D --> G[z は位置 2 のまま]
  G --> H[w を追加]
  H --> I[w は位置 3]
  I --> J[numIndices は 4]
```

find? は FVarId の検索表を使い、空いた位置の宣言は返しません。getAt? は位置が配列内なら宣言または none を返します。公式の [getAt? 実装](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/LocalContext.lean#L495-L496) は配列の強制添字演算 decls[i]! を使うため、範囲外の呼び出しは panic になります。直接比較では有効範囲の番号だけを渡します。Ruby の get_at? は負の添字も誤って末尾参照にしないよう、負数と範囲外で IndexError にします。

Lean の mkLocalDecl は FVarId が一意であることを前提にしています。実装自体は重複を検査しないため、Ruby も直接比較したその挙動に合わせますが、重複 ID は API の前提を破る入力です。nondep let の値は通常 value? から隠れ、allow_nondep: true のときだけ見えます。束縛項を作る API は通常の let の名前・型・値を保ちます。nondep let は既定では、使用されると nondep 属性付き let として保ちます。generalize_nondep_let: true を指定した場合は仮定として一般化し、使われない let は remove_dead_let: true で取り除けます。

Ruby は補助宣言と完全名の対応表、ID または表示名による名前変更、未使用名の生成を実装しています。宣言更新 API は FVarId と index を変えない前提を検査してから、slot と検索表の両方を更新します。Lean と同じく FVarId は一意である前提です。Lean の LocalDecl.setBinderInfo は let 宣言で panic します。Ruby はこれを Error として拒否します。

名前の入出力は Ruby 側では文字列です。通常の名前に対する appendIndexAfter の末尾 _1, _2 … は直接比較していますが、Lean の Name.eraseMacroScopes が扱う hygienic macro scope は Ruby の文字列名では表現していません。

## 射影と検査入口

射影の対象が局所変数なら、有効な射影はその型からフィールド型を推論し、値自体は弱頭簡約で残ります。射影のインデックスが不正な場合、`Kernel.check` はエラーになります。一方 `whnf` は式をそのまま返し、`isDefEq` は不正な射影をそれ自身と比較すると真を返します。別インデックスの有効な射影とは等価になりません。これは各 API が式の妥当性検査を共有しているわけではないことを示すため、比較probeでは自己比較と有効射影との比較を別々に記録します。

## 直接比較

`ruby tools/local_context_parity_probe.rb` は `tools/LocalContextParity.lean` の `Kernel.check`、`Kernel.whnf`、`Kernel.isDefEqGuarded` の結果を Ruby と照合します。重複する表示名、匿名・内部 ID、文脈外の変数、通常・`nondep` let、依存 let、局所変数上の射影と不正な射影を扱います。固定期待値の回帰は `ruby test/local_context_parity_test.rb` です。

`ruby tools/local_context_slots_probe.rb` は Lean 4.37.1 の LocalContext と Ruby を15行で照合します。位置の欠番、末尾の詰め戻し、番号を再利用しないこと、同じ表示名、重複 ID の前提外の挙動、let の可視性、mkForall / mkLambda に対応する束縛項の構築、補助宣言名、名前変更と未使用名、単一・一括の宣言更新を確認します。検査環境へ変換した後に kernel_check と kernel_whnf でも使えることを確認します。
