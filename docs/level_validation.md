# 宇宙レベル検査の順序

`get_undef_param` はレベル木を左から先にたどり、許可リストにない最初のパラメータを返す。`max` と `imax` の左枝を先に調べる。mvar はパラメータではないため、この探索では無視する。

許可リストがない型検査でも、負の explicit level や不正な mvar ID は形式エラーとして検出する。共有部分木は同じ照会中に一度だけ調べる。

```text
宣言の型を検査
  ├─ 宣言名と重複するレベル引数を検査
  ├─ 型全体の metavariable / free variable を検査
  └─ 型を推論
       ├─ sort u  ──────────────┐
       └─ const C [u₁, …]       │
            引数個数を確認      │
            各レベルを順に確認  │
                    └───────────┴─ get_undef_param(level, allowed)
                                      左枝 → 右枝
```

したがって同じ宣言型に未知パラメータと universe mvar が両方あれば、先行する閉性検査が mvar を報告する。閉性検査を通った sort ではレベル木の左からの順序が使われ、定数の universe 引数では引数列の順序が先に適用される。たとえば `Poly [badFirst, badSecond]` は `badFirst` を報告する。

## 直接比較

Lean 4.37.1 の公式ソース `src/kernel/type_checker.cpp` では、`check_level` が `get_undef_param` を呼ぶ。`infer_constant` は宇宙引数の個数を先に調べ、その後 `check_level` を引数順に呼ぶ。`src/kernel/environment.cpp` は定数宣言の重複レベル引数と metavariable を型検査より前に確認する。

実行した比較:

```powershell
lean tools/LevelValidation.lean
ruby -Itest test/level_validation_test.rb
```

Lean と Ruby の結果は sort の木順で `z`、定数引数順で `badFirst`、重複パラメータと mvar の競合で重複パラメータとなった。宣言型中の mvar は未知パラメータより先に閉性検査で拒否された。
