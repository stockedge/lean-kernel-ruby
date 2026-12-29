import Lean.CoreM
open Lean

private def member (name : Name) (safety : DefinitionSafety) (type value : Expr) : DefinitionVal :=
  { name, levelParams := [], type, value, safety, hints := .regular 1 }

private def nameChecks (env : Environment) : IO Unit := do
  let family := fun (n : Name) (cs : List Name) =>
    InductiveType.mk n (mkSort .one) (cs.map fun c => Constructor.mk c (mkConst n))
  let a := family `ProbeA [`shared]
  let b := family `ProbeB [`shared]
  for (label, group) in [("same", [family `ProbeA [`shared, `shared]]),
      ("cross", [a, b]), ("family", [a, a]), ("rec", [family `ProbeA [`ProbeA.rec]]),
      ("valid", [a, family `ProbeB [`otherCtor]])] do
    let result := env.addDeclCore 1000000 1000 (.inductDecl [] 0 group false) none
    let answer := match result with
      | .ok _ => "ok"
      | .error (.alreadyDeclared _ n) => s!"alreadyDeclared {n}"
      | .error (.other msg) => s!"other {msg}"
      | _ => "unexpected"
    IO.println s!"SAFETY names {label} {answer}"

#eval show CoreM Unit from do
  let env ← getEnv
  nameChecks env
  let a := member `Group.a .unsafe (mkConst ``Nat) (mkRawNatLit 0)
  let safe := { a with safety := .safe }
  let levels := { a with levelParams := [`u] }
  for (label, entries) in [("empty", []), ("safe", [safe]), ("duplicate", [a, a]),
      ("levels", [a, levels]), ("safety", [a, { levels with safety := .partial }]),
      ("bodyLast", [{ a with value := mkConst `Missing }, a])] do
    let .error (.other text) := env.addDeclCore 1000000 1000 (.mutualDefnDecl entries) none
      | throwError "expected mutual error {label}"
    IO.println s!"SAFETY mutual {label} {text}"

private def probe (label : String) (s : DefinitionSafety) : CoreM Unit := do
  let nat := mkConst ``Nat
  let ty := member `ProbeTy s (mkSort .one) nat
  let x := member `ProbeX s (mkConst `ProbeTy) (mkRawNatLit 3)
  let env ← getEnv
  let add := fun (e : Environment) ds ↦ e.addDeclCore 1000000 1000 (.mutualDefnDecl ds) none
  let someEnv := add env [ty]
  IO.println s!"SAFETY {label} single {someEnv.isOk}"
  IO.println s!"SAFETY {label} header {(add env [ty,x]).isOk}"
  let identity := mkLambda `x .default (mkConst `ProbeTy) (mkBVar 0)
  let use := member `ProbeUse s nat (mkApp identity (mkRawNatLit 3))
  IO.println s!"SAFETY {label} forward {(add env [use,ty]).isOk}"
  let self := member `ProbeSelf s nat (mkConst `ProbeSelf)
  IO.println s!"SAFETY {label} self {(add env [self]).isOk}"
  let single := fun (e : Environment) d ↦ (e.addDeclCore 1000000 1000 (.defnDecl d) none).isOk
  IO.println s!"SAFETY {label} singleSelf {single env self}"
  IO.println s!"SAFETY {label} singleClosed {single env ty}"
  IO.println s!"SAFETY {label} duplicate {(add env [ty,ty]).isOk}"
  if let .ok e := someEnv then
    let ref := mkConst `ProbeTy
    IO.println s!"SAFETY {label} check {(Kernel.check e {} ref).isOk}"
    IO.println s!"SAFETY {label} whnf {(Kernel.whnf e {} ref).toOption == some nat}"
    IO.println s!"SAFETY {label} equal {Kernel.isDefEqGuarded e {} ref nat}"
    IO.println s!"SAFETY {label} reverse {Kernel.isDefEqGuarded e {} nat ref}"
    let ax := Declaration.axiomDecl { name := `A, levelParams := [], type := ref, isUnsafe := true }
    let op := fun t v ↦ Declaration.opaqueDecl {
      name := `O, levelParams := [], type := t, value := v, isUnsafe := true }
    let check := fun d ↦ (e.addDeclCore 1000000 1000 d none).isOk
    IO.println s!"SAFETY {label} unsafeAxiom {check ax}"
    IO.println s!"SAFETY {label} opaqueType {check (op ref (mkRawNatLit 0))}"
    IO.println s!"SAFETY {label} opaqueBody {check (op (mkSort .one) ref)}"
    IO.println s!"SAFETY {label} opaqueClosed {check (op (mkSort .one) nat)}"
    IO.println s!"SAFETY {label} singleRef {single e x}"
    IO.println s!"SAFETY {label} conversion {(add e [x]).isOk}"
    for (mode, tag) in [("safe", DefinitionSafety.safe), ("partial", .partial), ("unsafe", .unsafe)] do
      let y := member `ProbeY tag (mkSort .one) (mkConst `ProbeTy)
      let decl := if mode == "safe" then Declaration.defnDecl y else .mutualDefnDecl [y]
      let ok := (e.addDeclCore 1000000 1000 decl none).isOk
      IO.println s!"SAFETY {label} {mode} {ok}"

#eval probe "safe" .safe
#eval probe "partial" .partial
#eval probe "unsafe" .unsafe

private def familyProbe (flag : Bool) : CoreM Unit := do
  let env ← getEnv
  let t := mkConst `TreeProbe
  let nat := mkConst ``Nat
  let arrow := fun a b ↦ mkForall `x .default a b
  let add := fun field result ↦
    let ctor := Constructor.mk `TreeProbe.mk (arrow field result)
    let decl := Declaration.inductDecl [] 0 [⟨`TreeProbe, mkSort .one, [ctor]⟩] flag
    env.addDeclCore 1000000 1000 decl none
  let tag := if flag then "unsafe" else "safe"
  IO.println s!"SAFETY {tag} negative {(add (arrow t nat) t).isOk}"
  IO.println s!"SAFETY {tag} wrongResult {(add nat nat).isOk}"
  IO.println s!"SAFETY {tag} largeField {(add (mkSort .one) t).isOk}"
  let field := mkApp t (mkRawNatLit 0)
  let ctor := Constructor.mk `TreeProbe.mk (arrow nat (arrow field (mkApp t (mkBVar 1))))
  let decl := Declaration.inductDecl [] 1 [⟨`TreeProbe, arrow nat (mkSort .one), [ctor]⟩] flag
  IO.println s!"SAFETY {tag} differentParam {(env.addDeclCore 1000000 1000 decl none).isOk}"
  let .ok e := add nat t | throwError "missing family"
  let id : FVarId := ⟨`subject⟩
  let ctx := ({} : LocalContext).mkLocalDecl id `subject t
  let localField := Expr.proj `TreeProbe 0 (mkFVar id)
  let directField := Expr.proj `TreeProbe 0 (mkApp (mkConst `TreeProbe.mk) (mkRawNatLit 1))
  let missingField := Expr.proj `TreeProbe 1 (mkFVar id)
  for (label, term) in [("localField", localField), ("directField", directField),
                        ("missingField", missingField)] do
    let ok := (Kernel.check e ctx term).toOption == some nat
    IO.println s!"SAFETY {tag} {label} {ok}"
  for (label, name, us) in [("type", `TreeProbe, []), ("ctor", `TreeProbe.mk, []),
      ("rec", `TreeProbe.rec, [Level.one])] do
    let some info := e.find? name | throwError "missing constant"
    for (mode, s) in [("Safe", DefinitionSafety.safe), ("Unsafe", .unsafe)] do
      let value := mkConst name us
      let type := info.type.instantiateLevelParams info.levelParams us
      let decl := Declaration.defnDecl (member `User s type value)
      IO.println s!"SAFETY {tag} {label}{mode} {(e.addDeclCore 1000000 1000 decl none).isOk}"

#eval familyProbe false
#eval familyProbe true

-- 個々の定義は前の関数を指すだけで、自分自身には戻らない。
#eval show CoreM Unit from do
  let n := mkConst ``Nat
  let fn := mkForall `x .default n n
  let mut value := mkLambda `x .default n (mkBVar 0)
  let mut defs := []
  for i in [:10001] do
    let name := Name.num `AliasProbe i
    defs := member name .unsafe fn value :: defs
    value := mkConst name
  let .ok env := (← getEnv).addDeclCore 0 1000 (.mutualDefnDecl defs) none
    | throwError "alias group rejected"
  let x := mkRawNatLit 7
  let result := Kernel.whnf env {} (mkApp value x)
  IO.println s!"SAFETY alias long {result.toOption == some x}"
  let idFn := mkConst (Name.num `AliasProbe 0)
  let mut nested := x
  for _ in [:10002] do nested := mkApp idFn nested
  IO.println s!"SAFETY alias repeated {(Kernel.whnf env {} nested).toOption == some x}"
