import Lean
open Lean

private def ax (name : Name) (levels : List Name) (type : Expr) : Declaration :=
  .axiomDecl ⟨⟨name, levels, type⟩, false⟩

private def resultText (result : Except Kernel.Exception Environment) : String :=
  match result with
  | .ok _ => "ok"
  | .error (Kernel.Exception.other text) => text
  | .error _ => "non-other-error"

private def report (label : String) (env : Environment) (decl : Declaration) : IO Unit :=
  IO.println s!"LEVELVAL {label} {resultText (env.addDeclCore 0 1000 decl none)}"

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let u := Level.param `allowed
  report "sort-order" env (ax `BadSort [`allowed]
    (mkSort (.max (.succ u) (.max (.param `z) (.param `a)))))

  let .ok poly := env.addDeclCore 0 1000 (ax `Poly [`p, `q] (mkSort .zero)) none
    | throw <| IO.userError "Poly setup failed"
  report "constant-order" poly (ax `Use [`allowed]
    (mkConst `Poly [.param `badFirst, .param `badSecond]))

  report "mvar-before-parameter" env (ax `HasMVar []
    (mkSort (.max (.param `unknown) (.mvar ⟨`hole⟩))))

  report "duplicate-before-mvar" env (ax `Dup [`u, `u]
    (mkSort (.mvar ⟨`hole⟩)))
