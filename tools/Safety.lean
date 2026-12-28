import Lean.CoreM
open Lean

private def member (name : Name) (safety : DefinitionSafety) (type value : Expr) : DefinitionVal :=
  { name, levelParams := [], type, value, safety, hints := .regular 1 }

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
