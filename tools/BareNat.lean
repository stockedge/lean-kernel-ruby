import Lean.CoreM
open Lean

-- 型検査をせずに whnf に直接渡したときの組み込み演算の認識条件を調べる。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let ops := [``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.div,
              ``Nat.mod, ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
              ``Nat.shiftRight, ``Nat.beq, ``Nat.ble]
  for op in ops do
    for levels in [[], [Level.zero]] do
      let first := mkApp (mkConst op levels) (mkRawNatLit 6)
      let term := if op == ``Nat.succ then first else mkApp first (mkRawNatLit 2)
      let result := match Kernel.whnf env {} term with
        | .ok value => if value == term then "stuck" else toString value
        | .error _ => "error"
      IO.println s!"HEAD {op} {levels.length} {result}"
  let n := mkConst ``Nat
  let add := mkConst ``Nat.add
  let ax := fun name type => Declaration.axiomDecl { name, type, levelParams := [], isUnsafe := false }
  let .ok base := env.addDeclCore 0 10000 (ax ``Nat (mkSort .one)) none | throw <| IO.userError "Nat"
  let arrow := fun t => mkForall .anonymous .default n t
  let .ok ctx := base.addDeclCore 0 10000 (ax ``Nat.add (arrow (arrow n))) none
    | throw <| IO.userError "Nat.add"
  let .ok ctx := ctx.addDeclCore 0 10000 (ax `x n) none | throw <| IO.userError "x"
  for lhs in [mkConst `x, mkRawNatLit 6] do
    let term := mkApp2 add lhs (mkRawNatLit 2)
    let .ok value := Kernel.whnf ctx {} term | throw <| IO.userError "whnf"
    IO.println s!"AXIOM {lhs} {if value == term then "stuck" else toString value}"
  let .ok ctx := ctx.addDeclCore 0 10000 (ax ``Nat.succ (arrow n)) none | throw <| IO.userError "succ"
  let x := mkConst `x
  let inc := mkApp (mkConst ``Nat.succ)
  let sum := mkApp2 add x (mkRawNatLit 2)
  let .ok eq := Kernel.isDefEq ctx {} sum (inc (inc x)) | throw <| IO.userError "isDefEq"
  IO.println s!"AXIOM equal {eq}"

  -- 本体のない Nat.add の型だけから x + 0 = x を導いてはいけない。
  let .ok ctx := ctx.addDeclCore 0 10000 (ax `P (arrow (mkSort .zero))) none
    | throw <| IO.userError "P"
  let pred := mkApp (mkConst `P)
  for (label, lhs, rhs, target) in [
      ("openZero", x, 0, x), ("openSucc", x, 2, inc (inc x)),
      ("closed", mkRawNatLit 6, 2, mkRawNatLit 8), ("wrong", mkRawNatLit 6, 2, mkRawNatLit 9)] do
    let given := pred (mkApp2 add lhs (mkRawNatLit rhs))
    let .ok localEnv := ctx.addDeclCore 0 10000 (ax `h given) none | throw <| IO.userError "h"
    let thm := Declaration.thmDecl {
      name := `claim, levelParams := [], type := pred target, value := mkConst `h, all := [`claim] }
    let result ← match localEnv.addDeclCore 0 10000 thm none with
      | .ok _ => pure "ok"
      | .error (.declTypeMismatch ..) => pure "mismatch"
      | .error _ => throw <| IO.userError "unexpected claim error"
    IO.println s!"CLAIM {label} {result}"

-- 教材の Nat.rec による加算を空の環境で検査し、開いた式の停止位置を調べる。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let n := mkConst ``Nat
  let arrow := fun t => mkForall `x .default n t
  let ctors := [Constructor.mk ``Nat.zero n, Constructor.mk ``Nat.succ (arrow n)]
  let decl := Declaration.inductDecl [] 0 [⟨``Nat, mkSort .one, ctors⟩] false
  let .ok env := env.addDeclCore 0 10000 decl none | throw <| IO.userError "Nat"
  let lam := fun body => mkLambda `x .default n body
  let succ := mkApp (mkConst ``Nat.succ)
  let step := lam (lam (succ (mkBVar 0)))
  let iter := fun x y => mkApp4 (mkConst ``Nat.rec [.one]) (lam n) x step y
  let body := lam (lam (iter (mkBVar 1) (mkBVar 0)))
  let add := Declaration.defnDecl {
    name := ``Nat.add, levelParams := [], type := arrow (arrow n), value := body,
    hints := .regular 1, safety := .safe, all := [``Nat.add] }
  let .ok env := env.addDeclCore 0 10000 add none | throw <| IO.userError "Nat.add"
  let ax := Declaration.axiomDecl { name := `x, levelParams := [], type := n, isUnsafe := false }
  let .ok env := env.addDeclCore 0 10000 ax none | throw <| IO.userError "x"
  let x := mkConst `x
  let plus := mkApp (mkConst ``Nat.add) x
  for (label, term, expected) in [
      ("partial", plus, lam (iter x (mkBVar 0))), ("zero", mkApp plus (mkRawNatLit 0), x),
      ("two", mkApp plus (mkRawNatLit 2), succ (iter x (mkRawNatLit 1))),
      ("open", mkApp plus x, iter x x)] do
    let .ok result := Kernel.whnf env {} term | throw <| IO.userError label
    IO.println s!"ADDREC {label} {result == expected}"

-- Nat.zero は公理、唯一のコンストラクタは Nat.unit として登録する。
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let n := mkConst ``Nat
  let decl := Declaration.inductDecl [] 0 [⟨``Nat, mkSort .one, [⟨`Nat.unit, n⟩]⟩] false
  let .ok env := env.addDeclCore 0 10000 decl none | throw <| IO.userError "Nat.unit"
  let zero := Declaration.axiomDecl { name := ``Nat.zero, levelParams := [], type := n, isUnsafe := false }
  let .ok env := env.addDeclCore 0 10000 zero none | throw <| IO.userError "Nat.zero"
  let motive := mkLambda `x .default n n
  for (label, major) in [("literal", mkRawNatLit 0), ("explicit", mkConst ``Nat.zero),
                         ("ctor", mkConst `Nat.unit)] do
    let term := mkApp3 (mkConst ``Nat.rec [.one]) motive (mkRawNatLit 7) major
    unless (Kernel.check env {} term).isOk do throw <| IO.userError s!"invalid Nat.rec {label}"
    let .ok result := Kernel.whnf env {} term | throw <| IO.userError "Nat.rec"
    IO.println s!"NATREC {label} {if result == term then "stuck" else toString result}"

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let n := mkRawNatLit 0
  for (label, term) in [("nat", mkProj ``Nat 0 n), ("str", mkProj ``String 0 (mkStrLit "")),
                        ("other", mkProj ``String 0 n), ("max", mkProj ``Nat (2^63-1) n),
                        ("large", mkProj ``Nat (2^63) n)] do
    let result := match Kernel.check env {} term with
      | .error (.invalidProj ..) => "invalidProj"
      | .error (.unknownConstant _ name) => s!"missing {name}"
      | .error _ => "other"
      | .ok _ => "ok"
    IO.println s!"BAREPROJ {label} {result}"
