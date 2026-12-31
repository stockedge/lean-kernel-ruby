# PredTrans の再検査と循環判定

Std の再検査では `Lean.Order.PredTrans.instLawfulMonad` が「循環した簡約」として失敗した。対象となったのは `Lean.Order.PredTrans.0` の射影で、局所文脈の深さは 17、文脈をさかのぼった段数は 0 だった。再現時に重なった二つの式は構造上は異なっていたが、束縛変数名だけが違い、α 同値だった。

原因は、適用式の関数部を更新するかどうかの判定に、束縛変数名まで比較する構造比較を使っていたことだった。`core_frame` の循環検出と `core_head` のキャッシュでは束縛変数名を無視するため、名前だけ変わった関数部を更新と誤認すると、再構築した式が外側の式と同じ循環キーに戻る。関数部が α 同値なら進展していないと判定するよう修正した。α 同値でない関数部は引き続き再構築する。

Lean 4.37.1 の根拠は `src/kernel/type_checker.cpp:513` の `f == f0` 判定、`src/kernel/expr_eq_fn.h:15` の `operator==`、および `src/kernel/expr_eq_fn.cpp:88-92,111-112` の比較実装である。`operator==` は `is_equal` を呼び、`is_equal` は `expr_eq_fn<false>` を使う。この比較では λ と Π の束縛名・束縛情報を比較しない。Ruby 側も同じ意味になるよう `alpha_equal?` で進展を判定する。

```text
適用式の関数部を簡約
  ├─ λ になった                 → β 簡約
  ├─ 元の関数部と α 同値        → 進展なし。元の式を返す
  └─ α 同値でない関数部になった → 適用式を再構築して続ける
```

循環検出キーに簡約モードのフラグを含める回帰テストもある。同じ式・文脈でも異なるモードなら別の計算として扱い、同一モードでの再入は循環として検出する。この修正は今回の PredTrans 失敗とは独立している。

依存宣言 98 件を新しい checker で依存関係検査付きで再検査した結果、欠落依存は 0 件で、対象宣言を含めて通過した。内訳は `checked` 74 件、`generated` 19 件、`primitive` 3 件、`assumed` 2 件。

公開コマンドでの再検査:

```powershell
ruby tools/module_replay.rb Std --steps=2000000 --only=Lean.Order.PredTrans.instLawfulMonad
```

回帰テスト:

```powershell
ruby -Itest test/comparison_cache_test.rb --name '/cached_alpha_renamed_head_does_not_count_as_reduction_progress|core_cycle_guard_distinguishes_cheap_reduction_modes/'
```
