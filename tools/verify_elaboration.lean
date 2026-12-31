import Lean

open Lean

private def fieldAt (xs : Array Json) (index : Nat) : Except String Json :=
  match xs[index]? with
  | some value => .ok value
  | none => .error s!"missing JSON array field {index}"

private def exactFields (actual expected : Nat) (label : String) : Except String Unit :=
  if actual == expected then .ok () else .error s!"{label} expects exactly {expected} fields"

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

private def decodeName (json : Json) : Except String Name := do
  let object ← json.getObj?
  let keys := object.toList.map Prod.fst
  if keys != ["components"] then throw "name object must contain only components"
  let components ← json.getObjValAs? (Array Json) "components"
  components.foldlM (init := Name.anonymous) fun parent component => do
    let fields ← component.getArr?
    exactFields fields.size 2 "name component"
    let kind ← (← fieldAt fields 0).getStr?
    let value ← fieldAt fields 1
    match kind with
    | "str" => return Name.str parent (← value.getStr?)
    | "num" => return Name.num parent (← value.getNat?)
    | _ => throw s!"unsupported name component {kind}"

private partial def decodeExpr (json : Json) (boundDepth : Nat := 0) : Except String Expr := do
  let fields ← json.getArr?
  let tagJson ← fieldAt fields 0
  let tag ← tagJson.getStr?
  match tag with
  | "sort" =>
      exactFields fields.size 2 tag
      let levelJson ← fieldAt fields 1
      return mkSort (levelOfNat (← levelJson.getNat?))
  | "nat" =>
      exactFields fields.size 2 tag
      let valueJson ← fieldAt fields 1
      return mkRawNatLit (← valueJson.getNat?)
  | "const" =>
      exactFields fields.size 3 tag
      let nameJson ← fieldAt fields 1
      let levelsJson ← fieldAt fields 2
      let levels ← levelsJson.getArr?
      let levels ← levels.mapM fun level => do
        return levelOfNat (← level.getNat?)
      return mkConst (← decodeName nameJson) levels.toList
  | "var" =>
      exactFields fields.size 2 tag
      let indexJson ← fieldAt fields 1
      let index ← indexJson.getNat?
      if index >= boundDepth then throw s!"loose variable index {index} at binder depth {boundDepth}"
      return mkBVar index
  | "app" =>
      exactFields fields.size 3 tag
      let functionJson ← fieldAt fields 1
      let argumentJson ← fieldAt fields 2
      return mkApp (← decodeExpr functionJson boundDepth) (← decodeExpr argumentJson boundDepth)
  | "lam" | "pi" =>
      if fields.size != 3 && fields.size != 5 then throw s!"{tag} expects exactly 3 or 5 fields"
      let domainJson ← fieldAt fields 1
      let bodyJson ← fieldAt fields 2
      let name ← match fields[3]? with
        | some value => decodeName value
        | none => pure Name.anonymous
      let info ← match fields[4]? with
        | some value => do binderInfoOf (← value.getStr?)
        | none => pure BinderInfo.default
      let domain ← decodeExpr domainJson boundDepth
      let body ← decodeExpr bodyJson (boundDepth + 1)
      if tag == "lam" then return mkLambda name info domain body
      else return mkForall name info domain body
  | "let" =>
      exactFields fields.size 6 tag
      let typeJson ← fieldAt fields 1
      let valueJson ← fieldAt fields 2
      let bodyJson ← fieldAt fields 3
      let nameJson ← fieldAt fields 4
      let nondepJson ← fieldAt fields 5
      let name ← decodeName nameJson
      let nondep ← nondepJson.getBool?
      let type ← decodeExpr typeJson boundDepth
      let value ← decodeExpr valueJson boundDepth
      let body ← decodeExpr bodyJson (boundDepth + 1)
      return mkLet name type value body nondep
  | _ => .error s!"unsupported expression tag {tag}"

private def response (id : Json) (ok : Bool) (message : String) : Json :=
  Json.mkObj [("id", id), ("ok", toJson ok), ("message", toJson message)]

private def verifyCase (env : Environment) (json : Json) : Json := Id.run do
  let id := match json.getObjValAs? Nat "id" with
    | .ok value => toJson value
    | .error _ => Json.null
  let result := do
    let object ← json.getObj?
    let keys := object.toList.map Prod.fst
    if keys != ["id", "term", "type"] then throw "case must contain exactly id, term, and type"
    let _ ← json.getObjValAs? Nat "id"
    let termJson ← json.getObjValAs? Json "term"
    let typeJson ← json.getObjValAs? Json "type"
    let term ← decodeExpr termJson
    let expected ← decodeExpr typeJson
    pure (term, expected)
  match result with
  | .error error => return response id false s!"invalid structured input: {error}"
  | .ok (term, expected) =>
      match Kernel.check env {} term with
      | .error _ => return response id false "official Lean kernel rejected the term"
      | .ok actualType =>
          match Kernel.check env {} expected with
          | .error _ => return response id false "official Lean kernel rejected the supplied type"
          | .ok expectedType =>
              if !expectedType.isSort then return response id false "supplied expression is not a type"
              match Kernel.isDefEq env {} actualType expected with
              | .ok true => return response id true "official Lean 4.37.1 accepted the term at the supplied type"
              | .ok false => return response id false "official Lean inferred a different type"
              | .error _ => return response id false "official Lean could not compare the inferred and supplied types"

def main (args : List String) : IO Unit := do
  let some inputPath := args.head? | throw <| IO.userError "expected one structured JSON input file"
  let input ← IO.FS.readFile inputPath
  let result := do
    let json ← Json.parse input
    let object ← json.getObj?
    if object.toList.map Prod.fst != ["cases"] then throw "input object must contain only cases"
    let cases ← json.getObjValAs? (Array Json) "cases"
    pure cases
  match result with
  | .error error => IO.println (Json.mkObj [("error", toJson s!"invalid structured input: {error}")]).compress
  | .ok cases =>
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Lean }] {}
      IO.println (Json.mkObj [("results", toJson (cases.map (verifyCase env)))]).compress
