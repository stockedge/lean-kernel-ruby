import Lean

open Lean

private def fieldAt (xs : Array Json) (index : Nat) : Except String Json :=
  match xs[index]? with
  | some value => .ok value
  | none => .error s!"missing JSON array field {index}"

private def nameOfString (text : String) : Name :=
  (text.splitOn ".").foldl Name.str Name.anonymous

private def levelOfNat : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (levelOfNat n)

private def binderInfoOf (text : String) : Except String BinderInfo :=
  match text with
  | "default" => .ok .default
  | "implicit" => .ok .implicit
  | "strictImplicit" => .ok .strictImplicit
  | "instImplicit" => .ok .instImplicit
  | _ => .error s!"unsupported binder info {text}"

private partial def decodeExpr (json : Json) : Except String Expr := do
  let fields ← json.getArr?
  let tagJson ← fieldAt fields 0
  let tag ← tagJson.getStr?
  match tag with
  | "sort" =>
      let levelJson ← fieldAt fields 1
      return mkSort (levelOfNat (← levelJson.getNat?))
  | "nat" =>
      let valueJson ← fieldAt fields 1
      return mkRawNatLit (← valueJson.getNat?)
  | "const" =>
      let nameJson ← fieldAt fields 1
      let levelsJson ← fieldAt fields 2
      let levels ← levelsJson.getArr?
      let levels ← levels.mapM fun level => do
        return levelOfNat (← level.getNat?)
      return mkConst (nameOfString (← nameJson.getStr?)) levels.toList
  | "var" =>
      let indexJson ← fieldAt fields 1
      return mkBVar (← indexJson.getNat?)
  | "app" =>
      let functionJson ← fieldAt fields 1
      let argumentJson ← fieldAt fields 2
      return mkApp (← decodeExpr functionJson) (← decodeExpr argumentJson)
  | "lam" | "pi" =>
      let domainJson ← fieldAt fields 1
      let bodyJson ← fieldAt fields 2
      let name ← match fields[3]? with
        | some value => nameOfString <$> value.getStr?
        | none => pure Name.anonymous
      let info ← match fields[4]? with
        | some value => do binderInfoOf (← value.getStr?)
        | none => pure BinderInfo.default
      let domain ← decodeExpr domainJson
      let body ← decodeExpr bodyJson
      if tag == "lam" then return mkLambda name info domain body
      else return mkForall name info domain body
  | _ => .error s!"unsupported expression tag {tag}"

private def response (ok : Bool) (message : String) : Json :=
  Json.mkObj [("ok", toJson ok), ("message", toJson message)]

private def verifyCase (env : Environment) (json : Json) : Json := Id.run do
  let result := do
    let termJson ← json.getObjValAs? Json "term"
    let typeJson ← json.getObjValAs? Json "type"
    let term ← decodeExpr termJson
    let expected ← decodeExpr typeJson
    pure (term, expected)
  match result with
  | .error error => return response false s!"invalid structured input: {error}"
  | .ok (term, expected) =>
      match Kernel.check env {} term with
      | .error _ => return response false "official Lean kernel rejected the term"
      | .ok actualType =>
          match Kernel.check env {} expected with
          | .error _ => return response false "official Lean kernel rejected the supplied type"
          | .ok _ =>
              match Kernel.isDefEq env {} actualType expected with
              | .ok true => return response true "official Lean 4.37.1 accepted the term at the supplied type"
              | .ok false => return response false "official Lean inferred a different type"
              | .error _ => return response false "official Lean could not compare the inferred and supplied types"

def main (args : List String) : IO Unit := do
  let some inputPath := args.head? | throw <| IO.userError "expected one structured JSON input file"
  let input ← IO.FS.readFile inputPath
  let result := do
    let json ← Json.parse input
    let cases ← json.getObjValAs? (Array Json) "cases"
    pure cases
  match result with
  | .error error => IO.println (Json.mkObj [("error", toJson s!"invalid structured input: {error}")]).compress
  | .ok cases =>
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Lean }] {}
      IO.println (Json.mkObj [("results", toJson (cases.map (verifyCase env)))]).compress
