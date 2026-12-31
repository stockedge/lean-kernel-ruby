# PredTrans の再検査と循環判定

以前の Std 再検査では `Lean.Order.PredTrans.instLawfulMonad` が「循環した簡約」として失敗した。対象となったのは `Lean.Order.PredTrans.0` の射影で、局所文脈の深さは 17、文脈をさかのぼった段数は 0 だった。再現時に重なった二つの式は構造上は異なっていたが、束縛変数名だけが違い、α 同値だった。

原因は、適用式の関数部を更新するかどうかの判定に、束縛変数名まで比較する構造比較を使っていたことだった。`core_frame` の循環検出と `core_head` のキャッシュでは束縛変数名を無視するため、名前だけ変わった関数部を更新と誤認すると、再構築した式が外側の式と同じ循環キーに戻る。関数部が α 同値なら進展していないと判定するよう修正した。α 同値でない関数部は引き続き再構築する。

Lean 4.37.1 の根拠は `src/kernel/type_checker.cpp:513` の `f == f0` 判定、`src/kernel/expr_eq_fn.h:15` の `operator==`、および `src/kernel/expr_eq_fn.cpp:88-92,111-112` の比較実装である。`operator==` は `is_equal` を呼び、`is_equal` は `expr_eq_fn<false>` を使う。この比較では λ と Π の束縛名・束縛情報を比較しない。Ruby 側も同じ意味になるよう `alpha_equal?` で進展を判定する。

```text
適用式の関数部を簡約
  ├─ λ になった                 → β 簡約
  ├─ 元の関数部と α 同値        → 進展なし。元の式を返す
  └─ α 同値でない関数部になった → 適用式を再構築して続ける
```

循環検出キーに簡約モードのフラグを含める回帰テストもある。同じ式・文脈でも異なるモードなら別の計算として扱い、同一モードでの再入は循環として検出する。この修正は今回の PredTrans 失敗とは独立している。

修正後、既存 Std export を使って対象宣言と到達した依存先を再検査したところ、終了コード 0 で通過した。結果は `checked` 74 件、`generated` 19 件、`primitive` 3 件、`assumed` 2 件。この結果は選んだ宣言と依存先だけの検査であり、Std 全体の再検査ではない。別途、依存関係をすべて明示した 98 件の closure でも欠落依存 0 件で対象宣言まで通過した。

その後、コミット `23105a0` の Std export に対する選択再検査の記録も照合した。5つの `selected.json`（`selected-6c68ee4`、`additional-6c68ee4`、`extcheck-e2a001f`、`extmore-7beb0d3`、`remaining-7beb0d3`）にある `failed` 107件と `blocked` 111件、計218件は、progress snapshot の80,259行と宣言名を完全一致で照合した。最終バッチでは154 roots を処理し、累計は `checked` 5,064件、`generated` 242件、`primitive` 4件、`assumed` 3件、計5,313件だった。バッチ間に重複があるため、件数を足して Std 全体の宣言数とはみなさない。この照合は記録名と状態の一致を確かめたもので、Std 全体の再検査が通ったという意味ではない。

```mermaid
flowchart LR
  A[既存 Std export] --> B[--only-file で選択 roots を指定]
  B --> C[ModuleReplay が依存先をたどる]
  C --> D[selected.json と progress.jsonl]
  D --> E[宣言名ごとに状態を照合]
  E --> F[選択範囲だけの結果]
```

`--only-file` を使う再現では、UTF-8 の1行ごとに root 名を記載します。空行・重複・存在しない root は拒否されます。確認時は JSON の状態件数だけでなく宣言名を照合し、必要な場合は `--from-export`、module 名、`--steps` を明示します。詳しくは[既存 export から選んだ宣言を再検査する](replay_existing_export.md)を参照してください。

既存 Std export から root 一覧を指定する形は次の通りです。`roots.txt` には一行に一つずつ、再検査したい完全修飾名を書きます。

```powershell
ruby tools/module_replay.rb `
  --from-export="../std-23105a0/tmp/Std/modules.jsonl" `
  --steps=2000000 `
  --only-file="tmp/replay-existing/Std/roots.txt" `
  Std
```

既存記録の照合では、5つの `selected.json` と progress snapshot にある `name` を完全一致で調べ、状態別の件数も突き合わせました。`failed` と `blocked` は別状態のまま扱い、まとめて一つの失敗件数にはしません。

公開コマンドでの再検査:

```powershell
ruby tools/module_replay.rb Std --steps=2000000 --only=Lean.Order.PredTrans.instLawfulMonad
```

既存 export を使う場合は `--from-export` にその `modules.jsonl` のパスを指定する。選択再検査の範囲と結果の扱いは [既存 export から選んだ宣言を再検査する](replay_existing_export.md) を参照。

回帰テスト:

```powershell
ruby -Itest test/comparison_cache_test.rb --name '/cached_alpha_renamed_head_does_not_count_as_reduction_progress|core_cycle_guard_distinguishes_cheap_reduction_modes/'
```
