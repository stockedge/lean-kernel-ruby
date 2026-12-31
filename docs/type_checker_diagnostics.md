# 型検査エラーの先行順

Lean 4.37.1 の `type_checker.cpp` に合わせ、各検査段階で先に失敗したエラーを保持する。

```text
application (f a)
  ├─ f の型を推論し、Π 型か確認
  │    └─ Π 型でなければ function expected（a はまだ検査しない）
  └─ Π 型なら a を検査し、引数型を照合

Π / λ
  ├─ binder domain を検査
  ├─ binder を局所文脈へ追加
  └─ body を検査

projection
  ├─ subject の型を推論して WHNF
  ├─ family と index を検査
  └─ constructor fields を順に調べる
```

直接比較では、非関数への適用が悪い引数より先に `funExpected` を報告し、適用可能な `Nat.succ` では未知の引数が先に `unknownConstant` となった。Π と λ はどちらも不正な domain を body の未知定数より先に報告した。projection は subject の未知定数を不正な index より先に報告し、既知の `Nat.zero` に対する構造不一致では projection 全体を `invalidProj` の payload にした。

```powershell
lean tools/TypeCheckerDiagnostics.lean
ruby -Itest test/type_checker_diagnostics_test.rb
```

6 件すべてで Lean の例外種別と payload が Ruby と一致した。この監査では修正が必要な差は見つからなかった。
