-- Expr.bvar 0 というデータを表す、閉じた項を作る。
-- Ruby 側には項と、公式カーネルで得た判定結果だけを渡す。
#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Name.anonymous
  let z := mkRawNatLit 0
  let x := mkApp (mkConst ``Expr.bvar) z
  let ty := mkApp (mkConst ``Expr.sort) (mkConst ``Level.zero)
  let bi := mkConst ``BinderInfo.default
  let levels := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Level)
  let samples := [
    x, mkApp (mkConst ``Expr.fvar) (mkApp (mkConst ``FVarId.mk) n),
    mkApp (mkConst ``Expr.mvar) (mkApp (mkConst ``MVarId.mk) n),
    ty, mkApp2 (mkConst ``Expr.const) n levels, mkApp2 (mkConst ``Expr.app) x x,
    mkApp4 (mkConst ``Expr.lam) n ty x bi, mkApp4 (mkConst ``Expr.forallE) n ty ty bi,
    mkApp5 (mkConst ``Expr.letE) n ty x x (mkConst ``Bool.false),
    mkApp (mkConst ``Expr.lit) (mkApp (mkConst ``Literal.natVal) z),
    mkApp2 (mkConst ``Expr.mdata) (mkConst ``MData.empty) x,
    mkApp3 (mkConst ``Expr.proj) n z x]
  let predicates := [``Expr.isBVar, ``Expr.isFVar, ``Expr.isMVar, ``Expr.isSort,
    ``Expr.isConst, ``Expr.isApp, ``Expr.isLambda, ``Expr.isForall, ``Expr.isLet,
    ``Expr.isLit, ``Expr.isMData, ``Expr.isProj]
  for sample in samples do
    let mut answers := #[]
    for predicate in predicates do
      let term := mkApp (mkConst predicate) sample
      let type ← ofExceptKernelException (Kernel.check env {} term)
      let result ← ofExceptKernelException (Kernel.whnf env {} term)
      unless type == mkConst ``Bool && (result == mkConst ``Bool.true || result == mkConst ``Bool.false) do
        throwError "unexpected result for {predicate}"
      answers := answers.push (toJson (result == mkConst ``Bool.true))
    let deps := sample.getUsedConstants.map exportName
    let row := Json.arr #[encodeTerm sample, toJson deps, toJson (predicates.map exportName), .arr answers]
    IO.println ("EXPR " ++ row.compress)
