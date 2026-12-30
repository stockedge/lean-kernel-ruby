import Lean.CoreM
import Lean.Parser.Extension
open Lean

private def emit (label : String) (error : Kernel.Exception) : CoreM Unit := do
  let message ← error.toMessageData (← getOptions) |>.toString
  IO.println ("NAME " ++ label ++ " " ++ (toJson message).compress)

#eval show CoreM Unit from do
  let env ← getEnv
  let env := env.toKernelEnv
  let coreEnv ← getEnv
  let tokens := (Parser.getTokenTable coreEnv).values.toList.filter fun token =>
    match token.toList with
    | [] => false
    | first :: rest => isIdFirst first && rest.all isIdRest
  IO.println ("TOKEN " ++ (toJson tokens).compress)
  let ctx : LocalContext := {}
  let strange := Name.str .anonymous "name with space"
  let dotted := Name.str .anonymous "a.b"
  let nested := Name.num (Name.str .anonymous "parent name") 2
  let nat := mkConst ``Nat
  let decl := Declaration.defnDecl {
    name := strange, levelParams := [], type := nat, value := mkRawNatLit 0,
    hints := .opaque, safety := .safe
  }
  emit "unknown" (.unknownConstant env strange)
  emit "already" (.alreadyDeclared env dotted)
  emit "decl" (.declTypeMismatch env decl (mkSort .one))
  emit "mvars" (.declHasMVars env nested (mkMVar ⟨`hole⟩))
  emit "fvars" (.declHasFVars env strange (mkFVar ⟨`local⟩))
  emit "fvar_plain" (.declHasFVars env strange (mkFVar ⟨`f⟩))
  emit "fvar_keyword" (.declHasFVars env strange (mkFVar ⟨`fun⟩))
  emit "fun" (.funExpected env ctx (mkApp (mkConst nested) nat))
  emit "type" (.typeExpected env ctx (mkRawNatLit 0))
  emit "let" (.letTypeMismatch env ctx dotted (mkSort .one) nat)
  emit "expr" (.exprTypeMismatch env ctx (mkRawNatLit 0) (mkSort .one))
  emit "app" (.appTypeMismatch env ctx (mkApp (mkConst nested) nat) (mkForall `x .default nat nat) (mkSort .one))
  emit "proj" (.invalidProj env ctx (mkProj strange 0 nat))
  emit "theorem" (.thmTypeIsNotProp env dotted nat)
  for (label, name) in [
    ("space", Name.str .anonymous "name with space"),
    ("dot", Name.str .anonymous "a.b"),
    ("reserved", Name.str .anonymous "fun"),
    ("subscript", Name.str .anonymous "x₂"),
    ("subscriptLetter", Name.str .anonymous "xₐ"),
    ("letterlike", Name.str .anonymous "℘"),
    ("latinExtended", Name.str .anonymous "é"),
    ("excludedGreek", Name.str .anonymous "λ"),
    ("excludedPi", Name.str .anonymous "Π"),
    ("combining", Name.str .anonymous "é"),
    ("symbol", Name.str .anonymous "☃"),
    ("multiplication", Name.str .anonymous "×"),
    ("leadingDigit", Name.str .anonymous "2x"),
    ("bangQuestion", Name.str .anonymous "x!?"),
    ("underscore", Name.str .anonymous "x_y"),
    ("hole", Name.str .anonymous "_"),
    ("hashPseudo", Name.str .anonymous "#0"),
    ("questionPseudo", Name.str .anonymous "?u"),
    ("openingQuote", Name.str .anonymous "«"),
    ("closer", Name.str .anonymous "has»closer")
  ] do
    emit ("identifier_" ++ label) (.unknownConstant env name)
  emit "other" (.other "custom diagnostic text")
  emit "timeout" .deterministicTimeout
  emit "memory" .excessiveMemory
  emit "depth" .deepRecursion
  emit "interrupted" .interrupted
