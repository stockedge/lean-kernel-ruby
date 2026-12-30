import Lean.CoreM
open Lean

inductive ProbeIndexed : Nat → Type where
  | mk (n : Nat) : ProbeIndexed (Nat.succ n)

inductive ProbeLoop : Type where
  | mk (next : ProbeLoop)

inductive ProbeDependent : Prop where
  | mk (n : Nat) (h : n = n)

inductive ProbeIndependent : Prop where
  | mk (n : Nat) (h : (0 : Nat) = 0)

private def category : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant"
  | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other .. => "other"
  | _ => "unexpected"

-- 一つの式に複数の誤りを入れ、どの検査で止まるかを記録する。
#eval show CoreM Unit from do
  let env ← getEnv
  let u := Level.param `u
  let v := Level.param `v
  let n := mkConst ``Nat
  let restricted := Declaration.axiomDecl ⟨⟨`Restricted, [`w], mkSort .one⟩, true⟩
  let .ok env := env.addDeclCore 0 0 restricted none | throwError "unsafe axiom"
  let cases := [
    ("absent", mkConst `Absent [u], []),
    ("extra", mkConst ``Nat [u], []),
    ("missing", mkConst ``List, []),
    ("restrictedArity", mkConst `Restricted [u, v], []),
    ("restrictedLevel", mkConst `Restricted [u], []),
    ("undefined", mkConst ``List [u], []),
    ("nested", mkSort (.max (.succ u) v), []),
    ("declared", mkSort (.max (.succ u) v), [`u]),
    ("duplicate", n, [`u, `v, `u, `v]),
    ("loose", mkApp (mkConst `Absent) (mkBVar 0), [])]
  for (label, type, levels) in cases do
    let d := Declaration.axiomDecl ⟨⟨`Bad, levels, type⟩, false⟩
    let message := match env.addDeclCore 0 0 d none with
      | .error (.other text) => text
      | .error (.unknownConstant _ name) => s!"unknownConstant {name}"
      | .error e => category e
      | .ok _ => "ok"
    IO.println s!"ORDER {label} {message}"
  let loose := mkApp (mkConst `Absent) (mkBVar 0)
  let .error (.other text) := Kernel.check env {} loose | throwError "loose variable expected"
  IO.println s!"ORDER standalone {text}"

private def diagnose (label : String) (decl : Declaration) : CoreM Unit := do
  let result := (← getEnv).addDeclCore 1000000 1000 decl none
  let kind := match result with
    | .ok _ => "ok"
    | .error e => category e
  IO.println s!"DIAG {label} {kind}"
  if let .error e := result then
    let msg ← e.toMessageData (← getOptions) |>.toString
    IO.println ("MESSAGE " ++ label ++ " " ++ (toJson msg).compress)
  if let .defnDecl d := decl then
    match result with
    | .error (.declTypeMismatch env (.defnDecl bad) given) =>
      let same := bad.name == d.name && bad.type == d.type && bad.value == d.value &&
        given == mkSort .one && (env.find? d.name).isNone
      IO.println s!"DETAIL {label} {same}"
    | .error (.funExpected _ _ expr) =>
      IO.println s!"DETAIL {label} {expr == d.value}"
    | .error (.invalidProj _ _ expr) =>
      if label == "badProj" then IO.println s!"DETAIL {label} {expr == d.value}"
    | .error (.letTypeMismatch _ _ name given expected) =>
      let same := name == `x && given == mkSort .one && expected == mkConst ``Nat
      IO.println s!"DETAIL {label} {same}"
    | .error (.appTypeMismatch _ _ expr fnTy argTy) =>
      let n := mkConst ``Nat
      let same := expr == d.value && fnTy == mkForall `x .default n n && argTy == mkSort .one
      IO.println s!"DETAIL {label} {same}"
    | _ => pure ()

#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let z := mkRawNatLit 0
  let f := mkFVar ⟨`f⟩
  let m := mkMVar ⟨`m⟩
  let decl := fun (t v : Expr) ↦ Declaration.defnDecl {
    name := `Probe, levelParams := [], type := t, value := v, hints := .opaque, safety := .safe }
  diagnose "valid" (decl n z)
  let bad := mkLambda `x .default n (mkApp (mkBVar 0) z)
  let original ← getEnv
  let same := match Kernel.check original {} bad with
    | .error (.funExpected env ctx expr) =>
      match ctx.getFVarIds with
      | #[x] => expr == mkApp (mkFVar x) z && (env.find? ``Nat).isSome &&
          (Kernel.check original ctx (mkFVar x)).toOption == some n
      | _ => false
    | _ => false
  IO.println s!"SCOPE appliedLocal {same}"
  diagnose "unknown" (decl n (mkConst `Absent))
  diagnose "duplicate" (.axiomDecl {name := ``Nat, levelParams := [], type := n, isUnsafe := false})
  diagnose "mismatch" (decl n n)
  let member := fun (name : Name) (value : Expr) ↦ ({
    name, levelParams := [], type := n, value, hints := .opaque, safety := .unsafe
  } : DefinitionVal)
  let group := [member `firstProbe (mkConst `secondProbe), member `secondProbe n]
  let original ← getEnv
  let matchesGroup := match original.addDeclCore 1000000 1000 (.mutualDefnDecl group) none with
    | .error (.declTypeMismatch env (.mutualDefnDecl ds) given) =>
      given == mkSort .one && ds.map (fun (d : DefinitionVal) => d.name) == [`firstProbe, `secondProbe] &&
        group.all fun d => (env.find? d.name).isSome && (original.find? d.name).isNone
    | _ => false
  IO.println s!"DETAIL mutual {matchesGroup}"
  let missing := { member `firstProbe z with type := mkConst `Absent }
  let late := member `secondProbe z
  diagnose "earlyHeaderSafety" (.mutualDefnDecl [missing, { late with safety := .partial }])
  diagnose "earlyHeaderLevels" (.mutualDefnDecl [missing, { late with levelParams := [`u] }])
  diagnose "sameHeaderSafety" (.mutualDefnDecl [late, { missing with safety := .partial }])
  diagnose "earlyBodySafety" (.mutualDefnDecl [
    member `firstProbe (mkConst `Absent), { late with safety := .partial }])
  diagnose "meta" (decl n m)
  diagnose "free" (decl n f)
  diagnose "both" (decl n (mkApp f m))
  diagnose "badHead" (decl n (mkApp z z))
  diagnose "badType" (decl z z)
  diagnose "badLet" (decl n (mkLet `x n n z))
  diagnose "badArg" (decl n (mkApp (mkConst ``Nat.succ) n))
  diagnose "badProj" (decl n (mkProj ``Nat 0 z))
  diagnose "loose" (decl n (mkBVar 0))
  diagnose "theorem" (.thmDecl {name := `Probe, levelParams := [], type := n, value := z})
  let u := Level.param `u
  let all := fun (body : Expr) ↦ mkForall `α .default (mkSort u)
    (mkForall `x .default (mkBVar 0) body)
  let statement := all (mkApp3 (mkConst ``Eq [u]) (mkBVar 1) (mkBVar 0) (mkBVar 0))
  let proof := mkLambda `α .default (mkSort u) (mkLambda `x .default (mkBVar 0)
    (mkApp2 (mkConst ``Eq.refl [u]) (mkBVar 1) (mkBVar 0)))
  let thm := fun (t v : Expr) ↦ Declaration.thmDecl {
    name := `Probe, levelParams := [`u], type := t, value := v }
  diagnose "polyRefl" (thm statement proof)
  diagnose "polyMismatch" (thm statement z)
  diagnose "polyNotProp" (thm (mkSort u) proof)
  diagnose "arity" (decl n (mkConst ``Nat [.one]))
  diagnose "missingRecLevel" (decl n (mkConst ``Nat.rec))
  diagnose "universe" (decl (mkSort (.param `u)) n)
  let projection := fun name idx domain result ↦
    decl (mkForall `x .default domain result)
      (mkLambda `x .default domain (mkProj name idx (mkBVar 0)))
  let indexed := mkApp (mkConst ``ProbeIndexed) z
  let loopType := mkConst ``ProbeLoop
  let eqZero := mkApp3 (mkConst ``Eq [.one]) n z z
  diagnose "indexed" (projection ``ProbeIndexed 0 indexed n)
  diagnose "indexedOverflow" (projection ``ProbeIndexed 1 indexed n)
  diagnose "indexedMax" (projection ``ProbeIndexed (2^63-1) indexed n)
  diagnose "dependentOverflow" (projection ``ProbeDependent 2 (mkConst ``ProbeDependent) eqZero)
  diagnose "recursive" (projection ``ProbeLoop 0 loopType loopType)
  diagnose "dependent" (projection ``ProbeDependent 1 (mkConst ``ProbeDependent) eqZero)
  diagnose "independent" (projection ``ProbeIndependent 1 (mkConst ``ProbeIndependent) eqZero)

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  for (label, term) in [("nat", mkRawNatLit 7), ("str", mkStrLit "abc"),
      ("natType", mkConst ``Nat), ("strType", mkConst ``String)] do
    let result := match Kernel.check env {} term with
      | .ok t => toString t
      | .error e => category e
    IO.println s!"BARE {label} {result}"

#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let add := fun (env : Kernel.Environment) n ↦
    let d := Declaration.defnDecl {
      name := `BranchValue, levelParams := [], type := mkConst ``Nat,
      value := mkRawNatLit n, hints := .regular 1, safety := .safe }
    env.addDeclCore 1000000 1000 d none
  let .ok left := add base 1 | throwError "left failed"
  let .ok right := add base 2 | throwError "right failed"
  for env in [base, left, right] do
    let value := (env.find? `BranchValue).bind (·.value?)
    IO.println s!"BRANCH {value.map toString |>.getD "none"} {(add env 3).isOk}"

def CountAlias := Nat

-- 型検査に失敗した式も、簡約単独の振る舞いは別に測る。
#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let z := mkRawNatLit 0
  let nil := mkApp (mkConst ``List.nil [.zero]) n
  let xs := mkApp3 (mkConst ``List.cons [.zero]) n z nil
  let arr := mkApp2 (mkConst ``Array.mk [.zero]) n xs
  for (label, expr) in [("field", mkProj ``Array 0 arr), ("missing", mkProj ``Array 1 arr),
      ("wrong", mkProj ``String 0 arr), ("unknown", mkProj `Absent 0 arr),
      ("many", mkProj ``List 0 xs), ("huge", mkProj ``Array (2^80) arr)] do
    let kind := match Kernel.check env {} expr with
      | .ok _ => "ok"
      | .error e => category e
    let result ← ofExceptKernelException (Kernel.whnf env {} expr)
    IO.println s!"FIELD {label} {kind} {result == expr} {result == xs} {result == z}"

def CountOuter := CountAlias
axiom countWitness : CountOuter

-- 生の式を使い、主引数の型が命題かどうかを調べる途中で失敗させる。
#eval show CoreM Unit from do
  let env ← getEnv
  let z := mkRawNatLit 0
  let idFn := mkLambda `A .default (mkSort .one) (mkLambda `x .default (mkBVar 0) (mkBVar 0))
  let recFn := mkApp3 (mkConst ``Nat.rec [.one]) z z z
  for (label, arg, expected) in [("literal", z, mkConst ``Nat),
      ("alias", mkConst ``countWitness, mkConst ``CountOuter)] do
    let major := mkApp2 idFn arg z
    let recResult := match Kernel.whnf env {} (mkApp recFn major) with
      | .error (.typeExpected _ _ e) => e == expected
      | _ => false
    let eqResult := match Kernel.isDefEq env {} major z with
      | .error (.typeExpected _ _ e) => e == expected
      | _ => false
    let checkResult := match Kernel.check env {} (mkForall `x .default arg (mkConst ``Nat)) with
      | .error (.typeExpected _ _ e) => e == arg
      | _ => false
    IO.println s!"SORTERROR {label} {recResult} {eqResult} {checkResult}"

#eval show CoreM Unit from do
  let env ← getEnv
  let zero := mkConst ``Nat.zero
  let u := Level.param `u
  let identity := mkLambda `α .implicit (mkSort u) (mkLambda `x .default (mkBVar 0) (mkBVar 0))
  for (label, e) in [("unknown", mkConst `NoSuch), ("free", mkFVar ⟨`x⟩),
      ("loose", mkBVar 0), ("meta", mkMVar ⟨`m⟩), ("arity", mkConst ``eagerReduce),
      ("extra", mkConst ``eagerReduce [.one, .one]), ("level", mkConst ``eagerReduce [u]),
      ("zero", zero), ("succ", mkApp (mkConst ``Nat.succ) zero),
      ("unknownProj", mkProj ``Array 0 (mkConst `NoSuch))] do
    let result := match Kernel.whnf env {} e with
      | .ok v => if v == e then "same" else if v == identity then "identity"
                 else if v == mkRawNatLit 1 then "one" else "unexpected"
      | .error err => category err
    IO.println s!"RAW {label} {(Kernel.check env {} e).isOk} {result}"

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let z := mkRawNatLit 0
  let drop := mkLambda `x .default n z
  let bad := mkApp drop (mkBVar 0)
  let wrap := fun e => mkLambda `y .default n e
  let missing := mkApp (mkConst `Absent) (mkBVar 0)
  let unused := mkLet `x n (mkBVar 0) z
  let yes := mkConst ``Bool.true
  let ignore := mkLambda `x .default n yes
  let outside := mkApp ignore (mkBVar 1)
  let mixed := mkApp ignore (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 1))
  for (label, a, b) in [("left", bad, z), ("right", z, bad), ("same", bad, bad),
      ("missing", missing, z), ("let", unused, z), ("bound", wrap bad, drop),
      ("outside", wrap (mkApp drop (mkBVar 1)), drop),
      ("reflectLoose", mkApp ignore (mkBVar 0), yes),
      ("mulRight", z, mkApp2 (mkConst ``Nat.mul) bad z),
      ("mulLeft", mkApp2 (mkConst ``Nat.mul) bad z, z),
      ("reflectOuter", wrap outside, ignore), ("reflectMixed", wrap mixed, ignore),
      ("reflectFree", mkApp ignore (mkFVar ⟨`x⟩), yes),
      ("reflectBoth", mkApp ignore (mkApp (mkFVar ⟨`x⟩) (mkBVar 0)), yes)] do
    let result := match Kernel.isDefEq env {} a b with
      | .ok v => toString v
      | .error (.other msg) => msg
      | .error err => category err
    IO.println s!"SCOPEEQ {label} {result}"

#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let add := fun (env : Kernel.Environment) name type ↦
    let d := Declaration.defnDecl {
      name, levelParams := [], type, value := mkRawNatLit 0, hints := .regular 1, safety := .safe }
    env.addDeclCore 1000000 1000 d none
  let aliasTy := mkConst ``CountOuter
  let .ok off := add (base.enableDiag false).resetDiag `First aliasTy | throwError "off"
  let .ok one := add (off.enableDiag true) `Second aliasTy | throwError "one"
  let .ok two := add one `Third aliasTy | throwError "two"
  let motive := mkLambda `x .default (mkConst ``Bool) (mkSort .one)
  let choice := mkApp4 (mkConst ``Bool.rec [Level.succ .one]) motive
    (mkConst ``Bool) (mkConst ``Nat) (mkConst ``Bool.true)
  let .ok recEnv := add two `Fourth choice | throwError "rec"
  let restored := recEnv.resetDiag.setDiagnostics one.getDiagnostics
  for env in [off, one, two, recEnv, recEnv.enableDiag false, recEnv.resetDiag, restored] do
    let count := fun n ↦ ((env.getDiagnostics.unfoldCounter.find? n).getD 0)
    IO.println s!"COUNT {env.isDiagnosticsEnabled} {count ``CountOuter} {count ``CountAlias} {count ``Bool.rec}"

-- 同じ型の別名を二度参照し、展開回数と再帰上限を同時に観察する。
#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let mut env := (← getEnv).toKernelEnv
  let mut previous := mkForall `x .default n n
  for i in [:2048] do
    let name := Name.num `AliasChain i
    let decl := Declaration.defnDecl {
      name, levelParams := [], type := mkSort .one, value := previous,
      hints := .regular 1, safety := .safe }
    let .ok next := env.addDeclCore 0 1000 decl none | throwError "alias registration"
    env := next
    previous := mkConst name
  let .ok ready := env.addDeclCore 0 1000 (.axiomDecl ⟨⟨`aliasFn, [], previous⟩, false⟩) none
    | throwError "alias function"
  let call := fun i => mkApp (mkConst `aliasFn) (mkRawNatLit i)
  let use := Declaration.defnDecl {
    name := `useAlias, levelParams := [], type := n,
    value := mkApp2 (mkConst ``Nat.add) (call 0) (call 1), hints := .opaque, safety := .safe }
  let .ok checked := ((ready.enableDiag true).resetDiag).addDeclCore 0 1 use none
    | throwError "deep alias failed"
  let count := fun i => (checked.getDiagnostics.unfoldCounter.find? (Name.num `AliasChain i)).getD 0
  IO.println s!"ALIASES 2048 {count 0} {count 2047}"
  let base := ready.resetDiag
  let onDiag := (base.enableDiag true).getDiagnostics
  let offDiag := (base.enableDiag false).getDiagnostics
  let record := Kernel.Environment.Diagnostics.recordUnfold
  let one := record onDiag `A
  for d in [record offDiag `A, onDiag, one, record one `A, record one `B] do
    let get := fun n => (d.unfoldCounter.find? n).getD 0
    IO.println s!"SNAPSHOT {Kernel.Environment.Diagnostics.isEnabled d} {get `A} {get `B}"

def EagerTwo (_ : Nat) := 2
axiom EagerP : Nat → Prop
axiom EagerGive (x : Nat) : EagerP (Nat.mul (EagerTwo x) 3)
axiom EagerTake : EagerP 6 → Nat

#eval show CoreM Unit from do
  let base := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  let n := mkConst ``Nat
  let x := mkBVar 0
  let product := mkApp2 (mkConst ``Nat.mul) (mkApp (mkConst ``EagerTwo) x) (mkRawNatLit 3)
  let ty := mkApp (mkConst ``EagerP) product
  let proof := mkApp (mkConst ``EagerGive) x
  for eager in [false, true, false] do
    let arg := if eager then mkApp2 (mkConst ``eagerReduce [.zero]) ty proof else proof
    let decl := Declaration.defnDecl {
      name := `TryEager, levelParams := [], type := mkForall `x .default n n,
      value := mkLambda `x .default n (mkApp (mkConst ``EagerTake) arg),
      hints := .opaque, safety := .safe }
    let .ok env := base.addDeclCore 1000000 1000 decl none | throwError "eager probe"
    let count := (env.getDiagnostics.unfoldCounter.find? ``Nat.mul).getD 0
    IO.println s!"EAGER {eager} {count}"

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let plain := mkLambda `other .default n (mkBVar 0)
  for (label, info) in [("default", BinderInfo.default), ("implicit", .implicit),
                        ("strictImplicit", .strictImplicit), ("instImplicit", .instImplicit)] do
    let fn := mkLambda `value info n (mkBVar 0)
    let .ok (.forallE name domain body bi) := Kernel.check env {} fn | throwError "binder probe"
    let kept := name == `value && bi == info && domain == n && body == n
    IO.println s!"BINDER {label} {kept} {Kernel.isDefEqGuarded env {} fn plain}"

#eval show CoreM Unit from do
  let bad := mkApp (mkConst ``Nat.succ) (mkBVar 0)
  let body := mkLet `y (mkBVar 1) (mkBVar 0) bad
  let fn := mkLambda `T .implicit (mkSort .one) (mkLambda `x .default (mkBVar 0) body)
  let .error (.appTypeMismatch _ ctx expr _ actual) := Kernel.check (← getEnv) {} fn
    | throwError "expected application mismatch"
  let #[t, x, y] := ctx.getFVarIds | throwError "expected three locals"
  let names := ctx.getFVarIds.toList.map fun id => (ctx.get! id).userName
  let same := names == [`T, `x, `y] && (ctx.get! t).binderInfo == .implicit &&
    (ctx.get! x).type == mkFVar t && (ctx.get! y).type == mkFVar t &&
    (ctx.get! y).value? == some (mkFVar x) && actual == mkFVar t &&
    expr == mkApp (mkConst ``Nat.succ) (mkFVar y)
  IO.println s!"SCOPE dependent {same}"
  let .ok ty := Kernel.check (← getEnv) ctx (mkFVar y) | throwError "recheck y"
  let .ok val := Kernel.whnf (← getEnv) ctx (mkFVar y) | throwError "reduce y"
  IO.println s!"SCOPE recheck {ty == mkFVar t && val == mkFVar x}"

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let id : FVarId := ⟨`x⟩
  let x := mkFVar id
  let z := mkRawNatLit 0
  for nondep in [false, true] do
    let ctx := ({} : LocalContext).mkLetDecl id `x n z nondep
    unless (ctx.get! id).value?.isNone == nondep do throwError "unexpected local visibility"
    let ty ← ofExceptKernelException (Kernel.check env ctx x)
    let val ← ofExceptKernelException (Kernel.whnf env ctx x)
    let eq := Kernel.isDefEqGuarded env ctx x z
    IO.println s!"LOCAL {nondep} {ty == n} {val == z} {val == x} {eq}"
    let term := mkLet `x n z (mkBVar 0) nondep
    let .letE _ _ _ _ stored := term | throwError "expected let"
    unless stored == nondep do throwError "unexpected let flag"
    let reduced ← ofExceptKernelException (Kernel.whnf env {} term)
    let dep := mkLet `T (mkSort .one) n (mkLambda `x .default (mkBVar 0) (mkBVar 0)) nondep
    let .letE _ _ _ _ flag ← ofExceptKernelException (Kernel.check env {} dep)
      | throwError "expected dependent result"
    IO.println s!"LETEXPR {nondep} {reduced == z} {flag} {term == mkLet `x n z (mkBVar 0)}"
#eval show CoreM Unit from do
  let env ← getEnv
  let u := Level.mvar ⟨`hole⟩
  let nested := Level.max (.param `w) (.succ u)
  for (label, e) in [("term", mkMVar ⟨`hole⟩), ("sort", mkSort u), ("nested", mkSort nested),
      ("constant", mkConst ``List [u]), ("absent", mkConst `Absent [u]),
      ("mixed", mkApp (mkFVar ⟨`x⟩) (mkSort u))] do
    let check := match Kernel.check env {} e with
      | .ok t => if t == mkSort (.succ u) then "succ" else "ok"
      | .error (.other msg) => msg
      | .error (.unknownConstant ..) => "unknown"
      | _ => "other"
    let d := Declaration.axiomDecl ⟨⟨`Probe, [], e⟩, false⟩
    let rejected := match env.addDeclCore 0 0 d none with
      | .error (.declHasMVars _ n t) => n == `Probe && t == e
      | _ => false
    IO.println s!"HOLE {label} {rejected} {check}"
