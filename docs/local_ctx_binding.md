# 局所文脈からの束縛構築と式走査

`local_ctx::mk_lambda` / `mk_pi` は指定した free variable 群を外側から抽象化し、内側から順に binder を作ります。let 宣言では `remove_dead_let` が false なら常に let を残し、true なら本体にその binder が残る場合だけ let を残します。残さない場合はその binder を loose BVar から取り除きます。宣言型と値に先行する局所変数が含まれる場合も、外側の binder を作る段階で正しい深さに抽象化します。

```mermaid
flowchart TD
    A[free variable 群を abstract] --> B[内側から宣言を処理]
    B --> C{let 宣言か}
    C -->|assumption| D[lambda または Pi を作る]
    C -->|let| E{remove_dead_let または usedLetOnly}
    E -->|false| F[let binder を残す]
    E -->|true| G{本体が binder を使うか}
    G -->|yes| F
    G -->|no| H[binder を落として BVar を下げる]
    F --> I[先行変数に依存する型・値も外側で abstract]
    D --> I
    H --> I
```

`tools/LocalContextBinding.lean` は Lean の `LocalContext.mkLambda` / `mkForall` を12ケースで直接試し、Ruby 側の `LocalContext#mk_lambda` / `mk_pi` と比較します。dead let の保持・除去、使用中 let、nondependent let の generalize、依存する binder 型、匿名名と文字 `_` の区別を含みます。Rec binder は通常の Lean `BinderInfo` にない内部情報なので、Ruby 内部 API の回帰テストを [binder metadata の説明](binder_transformations.md) に分けて記録しています。

`for_each_fn.cpp` は callback が false を返したノードの子を訪ねません。offset は Lambda / Pi / Let の body に入るときだけ増え、metadata と projection は offset を保ちます。Ruby の parity probe は、部分適用を含む順序、root での早期停止、metadata の中の binder と projection の深さを kind / offset の列として C++ と直接比較します。

```powershell
ruby test/local_context_binding_test.rb
ruby test/expr_traversal_test.rb
ruby tools/traversal_parity_probe.rb
```
