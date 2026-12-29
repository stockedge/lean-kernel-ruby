-- Export.lean の encodeTerm を使って、簡約が止まった位置を比較する。
set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let env ← getEnv
  let id : FVarId := ⟨`n⟩
  let ctx := ({} : LocalContext).mkLocalDecl id `n (mkConst ``Nat)
  let n := mkFVar id
  let z := mkRawNatLit 0
  let two := mkRawNatLit 2
  let s := mkApp (mkConst ``Nat.succ) n
  let ops := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.div, ``Nat.mod,
    ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
    ``Nat.beq, ``Nat.ble]
  let cases := [("nz", n, z), ("zn", z, n), ("nn", n, n), ("ns", n, s),
    ("sn", s, n), ("ss", s, s), ("nt", n, two), ("tn", two, n), ("tt", two, two)]
  for op in ops do
    for (label, a, b) in cases do
      let term := mkApp2 (mkConst op) a b
      let type ← ofExceptKernelException (Kernel.check env ctx term)
      let head ← ofExceptKernelException (Kernel.whnf env ctx term)
      let row := Json.arr #[toJson op.toString, toJson label, encodeTerm term,
        encodeTerm type, encodeTerm head]
      IO.println ("HEAD " ++ row.compress)
