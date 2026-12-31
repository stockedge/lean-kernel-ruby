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

## Name の構造と macro scope

局所宣言の user name は Lean では文字列ではなく `Name` の木です。Ruby では従来の文字列名もそのまま使えます。構成要素を区別して照合する場合は `MiniLean::Names::StructuredName` を使います。文字列構成要素の中のドットや数字を分割しないため、`"a.b"` 一成分と `a` の子 `b` は別の名前です。文字列と構造化名も同一視しません。

```mermaid
flowchart LR
  A[元の Name] --> B[Lean addMacroScope]
  B --> C[context と scope を持つ Name]
  C --> D[eraseMacroScopes]
  D -->|元の Name に戻る| A
  C --> E[LocalContext の user name 検索]
  E -->|構造全体で比較| F[一致する宣言だけを返す]
```

`StructuredName.add_macro_scope` は Lean 4.37.1 の `Name.addMacroScope` と同じ木を作り、同じ context への追加、context A から B への切替、複数成分からなる nested context、`erase_macro_scopes` を照合します。`get_unused_name` は入力名の macro scope を消してから検索し、衝突があれば Lean の `appendIndexAfter` と同じく末尾の文字列成分へ `_1`, `_2` を付けます。表示文字列を正規表現で分割して名前の同一性を判断することはありません。

`mk_lambda` / `mk_pi` は構造化名を項の binder 名にもそのまま渡します。既存の文字列利用は従来どおりです。数値成分は自然数に限定しています。

## 射影と検査入口

射影の対象が局所変数なら、有効な射影はその型からフィールド型を推論し、値自体は弱頭簡約で残ります。射影のインデックスが不正な場合、`Kernel.check` はエラーになります。一方 `whnf` は式をそのまま返し、`isDefEq` は不正な射影をそれ自身と比較すると真を返します。別インデックスの有効な射影とは等価になりません。これは各 API が式の妥当性検査を共有しているわけではないことを示すため、比較probeでは自己比較と有効射影との比較を別々に記録します。

## 直接比較

`ruby tools/local_context_parity_probe.rb` は `tools/LocalContextParity.lean` の `Kernel.check`、`Kernel.whnf`、`Kernel.isDefEqGuarded` の結果を Ruby と照合します。重複する表示名、匿名・内部 ID、文脈外の変数、通常・`nondep` let、依存 let、局所変数上の射影と不正な射影を扱います。固定期待値の回帰は `ruby test/local_context_parity_test.rb` です。

`ruby tools/local_context_slots_probe.rb` は Lean 4.37.1 の LocalContext と Ruby を17行で照合します。位置の欠番、末尾の詰め戻し、番号を再利用しないこと、同じ表示名、重複 ID の前提外の挙動、let の可視性、mkForall / mkLambda に対応する束縛項の構築、補助宣言名、名前変更と未使用名、単一・一括の宣言更新、macro scope を含む構造化名を確認します。名前比較は Lean と Ruby の Name 木の各成分を直接出力して行い、context A から B へ切り替えるときの既存 scope 番号も照合します。`_@` や `_hyg` を含む通常の文字列成分が、予約成分と取り違えられないことも確認します。検査環境へ変換した後に kernel_check と kernel_whnf でも使えることを確認します。

### C++ `local_ctx` の宣言 accessor と束縛構築

```mermaid
flowchart LR
  A[local_ctx.mk_local_decl] --> B[local_decl の index / ID / 表示名 / 型 / value / binderInfo]
  B --> C[mk_ref と find / get / get_type]
  B --> D[mk_lambda / mk_pi]
  D --> E[名前 / domain / body / binderInfo を照合]
  F[空の fvar 配列] --> G[本文をそのまま返す]
```

`ruby tools/local_context_native_probe.rb` は Lean 4.37.1 C++ `kernel::local_ctx` を直接呼び、15個の公開相当ケースと C++ `Rec` の3 accessor を Ruby と比べます。宣言 accessor と `mk_ref`、名前・fvar による lookup、let value、lambda / forall の binder metadata、未使用 let の除去、空の束縛リスト、複数 binder の依存順を確認します。binder info は default / implicit / strict implicit / instance implicit の4種を確認します。Native wrapper は `kernel/local_ctx.h` を include して同じ関数を呼び、Ruby の結果と固定ラベルごとに比較します。

### C++ 内部用 `Rec` binder

```mermaid
flowchart LR
  A[Lean public Expr.BinderInfo: four kinds] --> B[mk_local_decl / mk_lambda / mk_pi]
  C[C++ binder_info::Rec] --> D[mk_internal_local_decl]
  D --> E[mk_internal_lambda / mk_internal_pi]
  F[public constructor] --> G[Rec input rejected]
  E --> H[internal term carries rec metadata]
  H --> I[Checker public input still rejects rec]
```

C++ の `binder_info::Rec` は `local_decl.get_info()` から lambda / forall に保持されます。Lean 4.37.1 の公開 `Lean.Expr.BinderInfo` は default / implicit / strictImplicit / instImplicit の4 constructor だけで、C++ `Rec` に対応する constructor はありません（[`Lean/Expr.lean`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Expr.lean#L80-L89)、[`kernel/expr.h`](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/kernel/expr.h#L27-L40)）。Ruby では `mk_internal_local_decl` と `mk_internal_lambda` / `mk_internal_pi` がこの低水準 C++ 用 metadata を明示的に扱います。通常の `mk_local_decl`、`LocalDecl#set_binder_info`、`Terms.lam` / `Terms.pi` は4種のみ受け付け、Checker も `rec` を含む式入力を拒否します。

`test_internal_rec_marker_uses_explicit_non_public_interface` は内側 interface での出力形、public constructor の拒否、Checker の公開入力検証を確認します。Native probe の Rec 行は C++ local declaration、lambda、forall の3 accessor を Ruby 内部 interface と照合します。

初回は Lean 4.37.1 のソースと libc++ header を指定して wrapper を作ります。

```powershell
./tools/build_local_context_native.ps1 `
  -LeanSourceRoot "<Lean 4.37.1 source root>" `
  -LibcxxInclude "<libc++ include directory>"
ruby tools/local_context_native_probe.rb
```

この比較では低水準 C++ `local_ctx` の明示 FVarId 版を対象にします。`name_generator` convenience overload、buffer / initializer-list forwarding overload と C++ exception の文言はこの固定行列に含めません。
