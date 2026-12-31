import Lean
open Lean

@[extern "lean_ruby_add_decl_with_limits"]
opaque addDeclWithLimits (env : @& Kernel.Environment) (decl : @& Declaration) (maxHeartbeats : USize)
  (cancelTk? : @& Option IO.CancelToken) : UInt8

@[extern "lean_ruby_add_constant_info"]
opaque addConstantInfoNative (env : @& Kernel.Environment) (info : @& ConstantInfo) : Kernel.Environment

private def emit (label : String) (status : UInt8) : IO Unit := do
  IO.println s!"DECL_NATIVE {label} {status.toNat}"

private def mkAxiomDecl (name : Name) (type : Expr) : Declaration :=
  .axiomDecl { name, levelParams := [], type, isUnsafe := false }

private def definition (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe, all := [name] }

private def mkTheoremDecl (name : Name) (type value : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type, value, all := [name] }

private def mkOpaqueDecl (name : Name) (type value : Expr) : Declaration :=
  .opaqueDecl { name, levelParams := [], type, value, isUnsafe := false, all := [name] }

private def partialDefinition (name : Name) (type value : Expr) : DefinitionVal :=
  { name, levelParams := [], type, value, hints := .regular 0, safety := .partial, all := [name] }

private def withName : ConstantInfo → Name → ConstantInfo
  | .axiomInfo v, n => .axiomInfo { v with name := n }
  | .defnInfo v, n => .defnInfo { v with name := n }
  | .thmInfo v, n => .thmInfo { v with name := n }
  | .opaqueInfo v, n => .opaqueInfo { v with name := n }
  | .quotInfo v, n => .quotInfo { v with name := n }
  | .inductInfo v, n => .inductInfo { v with name := n }
  | .ctorInfo v, n => .ctorInfo { v with name := n }
  | .recInfo v, n => .recInfo { v with name := n }

private def infoRows (env : Kernel.Environment) : IO Unit := do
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
    let some (_, info) := env.constants.toList.find? (fun (_, info) => isKind info)
      | throw <| IO.userError s!"Lean environment has no {label} constant"
    let fresh := withName info (Name.str `NativeInfo label)
    let extended := addConstantInfoNative env fresh
    let stored := extended.constants.find? fresh.name
    IO.println s!"INFOADD {label} {if stored == some fresh then 1 else 0}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let kenv := env.toKernelEnv
  infoRows kenv
  if (← IO.getEnv "MINILEAN_INFO_ONLY") == some "1" then
    return
  let nat := mkConst ``Nat
  let proposition := mkAppN (mkConst ``Eq [Level.succ Level.zero]) #[nat, mkConst ``Nat.zero, mkConst ``Nat.zero]
  let sort0 := mkSort Level.zero
  let piNat := Expr.forallE `n nat nat BinderInfo.default
  let rawZero := mkRawNatLit 0
  let zero := mkConst ``Nat.zero
  let validSort := mkAxiomDecl `DeclSweep.validSort sort0
  let validPi := mkAxiomDecl `DeclSweep.validPi piNat
  let badLoose := mkAxiomDecl `DeclSweep.badLoose (mkBVar 0)
  let badNotSort := mkAxiomDecl `DeclSweep.badNotSort rawZero
  let duplicate := mkAxiomDecl ``Nat sort0
  let validDefinition := definition `DeclSweep.validDefinition nat zero
  let invalidDefinition := definition `DeclSweep.invalidDefinition nat sort0
  let proof := mkAppN (mkConst ``Eq.refl [Level.succ Level.zero]) #[nat, mkConst ``Nat.zero]
  let validTheorem := mkTheoremDecl `DeclSweep.validTheorem proposition proof
  let validOpaque := mkOpaqueDecl `DeclSweep.validOpaque nat zero
  let partialMember := partialDefinition `DeclSweep.partialMember nat zero
  let inductiveName := `DeclSweep.Inductive
  let inductiveDecl := Declaration.inductDecl [] 0
    [{ name := inductiveName, type := mkSort (Level.succ Level.zero),
       ctors := [{ name := `DeclSweep.Inductive.mk, type := mkConst inductiveName }] }] false
  let cancelled ← IO.CancelToken.new
  cancelled.set

  for limit in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] do
    emit s!"axiom-sort-{limit}" (addDeclWithLimits kenv validSort (USize.ofNat limit) none)
    emit s!"axiom-pi-{limit}" (addDeclWithLimits kenv validPi (USize.ofNat limit) none)
    emit s!"axiom-not-sort-{limit}" (addDeclWithLimits kenv badNotSort (USize.ofNat limit) none)
    emit s!"definition-valid-{limit}" (addDeclWithLimits kenv validDefinition (USize.ofNat limit) none)
    emit s!"definition-invalid-{limit}" (addDeclWithLimits kenv invalidDefinition (USize.ofNat limit) none)
    emit s!"theorem-valid-{limit}" (addDeclWithLimits kenv validTheorem (USize.ofNat limit) none)
    emit s!"opaque-valid-{limit}" (addDeclWithLimits kenv validOpaque (USize.ofNat limit) none)
    emit s!"mutual-partial-{limit}"
      (addDeclWithLimits kenv (.mutualDefnDecl [partialMember]) (USize.ofNat limit) none)
    emit s!"inductive-valid-{limit}" (addDeclWithLimits kenv inductiveDecl (USize.ofNat limit) none)

  emit "axiom-valid-cancelled" (addDeclWithLimits kenv validSort 8 (some cancelled))
  emit "axiom-loose-cancelled" (addDeclWithLimits kenv badLoose 8 (some cancelled))
  emit "axiom-duplicate-cancelled" (addDeclWithLimits kenv duplicate 8 (some cancelled))
