import Lean

open Lean

private def code (result : Except Kernel.Exception Kernel.Environment) : Nat :=
  match result with
  | .ok _ => 1
  | .error _ => 0

private def checkedRow (env : Kernel.Environment) (label : String) (decl : Declaration) : IO Unit :=
  IO.println s!"ENVADD {label}-checked {code (env.addDeclCore 0 10000 decl (cancelTk? := none))}"

private def uncheckedRow (env : Kernel.Environment) (label : String) (decl : Declaration) : IO Unit :=
  IO.println s!"ENVADD {label}-unchecked {code (env.addDeclWithoutChecking decl)}"

private def withName : ConstantInfo → Name → ConstantInfo
  | .axiomInfo v, n => .axiomInfo { v with name := n }
  | .defnInfo v, n => .defnInfo { v with name := n }
  | .thmInfo v, n => .thmInfo { v with name := n }
  | .opaqueInfo v, n => .opaqueInfo { v with name := n }
  | .quotInfo v, n => .quotInfo { v with name := n }
  | .inductInfo v, n => .inductInfo { v with name := n }
  | .ctorInfo v, n => .ctorInfo { v with name := n }
  | .recInfo v, n => .recInfo { v with name := n }

private def withType : ConstantInfo → Expr → ConstantInfo
  | .axiomInfo v, type => .axiomInfo { v with type }
  | .defnInfo v, type => .defnInfo { v with type }
  | .thmInfo v, type => .thmInfo { v with type }
  | .opaqueInfo v, type => .opaqueInfo { v with type }
  | .quotInfo v, type => .quotInfo { v with type }
  | .inductInfo v, type => .inductInfo { v with type }
  | .ctorInfo v, type => .ctorInfo { v with type }
  | .recInfo v, type => .recInfo { v with type }

private def sameInfo (map : ConstMap) (name : Name) (expected : ConstantInfo) : Bool :=
  map.find? name == some expected

private def mapRows (env : Kernel.Environment) : IO Unit := do
  let kinds : List (String × (ConstantInfo → Bool)) := [
    ("axiom", fun | .axiomInfo _ => true | _ => false),
    ("definition", fun | .defnInfo _ => true | _ => false),
    ("theorem", fun | .thmInfo _ => true | _ => false),
    ("opaque", fun | .opaqueInfo _ => true | _ => false),
    ("quotient", fun | .quotInfo _ => true | _ => false),
    ("inductive", fun | .inductInfo _ => true | _ => false),
    ("constructor", fun | .ctorInfo _ => true | _ => false),
    ("recursor", fun | .recInfo _ => true | _ => false)
  ]
  for (label, isKind) in kinds do
    let some (_, original) := env.constants.toList.find? (fun (_, info) => isKind info)
      | throw <| IO.userError s!"Lean environment has no {label} constant"
    let freshName := Name.str `EnvAdd label
    let freshInfo := withName original freshName
    let inserted := env.constants.insert freshName freshInfo
    IO.println s!"ENVADD info-{label} {sameInfo inserted freshName freshInfo}"
    let shadowInfo := withName original `Nat
    let shadowed := env.constants.insert `Nat shadowInfo
    IO.println s!"ENVADD duplicate-{label} {sameInfo shadowed `Nat shadowInfo}"
    let replacement := withType shadowInfo (mkSort .zero)
    let replaced := shadowed.insert `Nat replacement
    IO.println s!"ENVADD replace-{label} {sameInfo replaced `Nat replacement}"
    IO.println s!"ENVADD old-metadata-{label} {!sameInfo replaced `Nat shadowInfo}"
    IO.println s!"ENVADD original-{label} {sameInfo env.constants `Nat (env.constants.find? `Nat).get!}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let base := env.toKernelEnv
  let nat := mkConst ``Nat
  let valid : Declaration := .axiomDecl {
    name := `EnvAdd.Valid, levelParams := [], type := nat, isUnsafe := false
  }
  let badType : Declaration := .axiomDecl {
    name := `EnvAdd.BadType, levelParams := [], type := mkConst ``Nat.zero, isUnsafe := false
  }
  let badBody : Declaration := .defnDecl {
    name := `EnvAdd.BadBody, levelParams := [], type := nat,
    value := mkConst ``True.intro, hints := .regular 0, safety := .safe, all := [`EnvAdd.BadBody]
  }
  let duplicateLevels : Declaration := .axiomDecl {
    name := `EnvAdd.DuplicateLevels, levelParams := [`u, `u], type := mkSort (.param `u), isUnsafe := false
  }
  let collision : Declaration := .axiomDecl {
    name := `Nat, levelParams := [], type := mkSort .one, isUnsafe := false
  }
  for (label, decl) in #[("valid", valid), ("bad-type", badType), ("bad-body", badBody),
      ("duplicate-levels", duplicateLevels), ("collision", collision)] do
    checkedRow base label decl
    uncheckedRow base label decl
  mapRows base
