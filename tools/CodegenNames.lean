-- 同じ名前が両方の表にあるとき、公式カーネルが先に選ぶ表を調べる。
#eval show IO Unit from do
  let names : List Name := [
    .anonymous, `f, `f._boxed, `f._redArg, `f._closed_1, `f._lam_0, `f._elambda2, `f._cstage4,
    `f._boxed.more, `f._boxed2, `f._lam, `f._closed, .num `f._boxed 1, .str `f "1",
    .str `f "_closed_a.b", .str `f "_lam_x»", .str (.str .anonymous "x.y") "_boxed",
    .str `f "x._closed_0", .str `f "_elambda a", .str `f "_cstage.茶", .str `f "~#_closed_0"]
  for name in names do
    let generated := Kernel.Environment.looksLikeCodegenName name
    IO.println ("CODEGENNAME " ++ (toJson (exportName name, generated)).compress)
