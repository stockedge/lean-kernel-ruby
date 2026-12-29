import Lean.CoreM
open Lean
def passNat (x : Nat) := x
def ignoreNat (_ : Nat) := 0
structure ProbeWrap where
  x : Nat
def boxA (n : Nat) : ProbeWrap := ⟨n⟩
def boxB (n : Nat) : ProbeWrap := ⟨n⟩

structure EtaBox (α : Type) where
  value : α

-- 中身を取り出して、内側から同じ順序で箱を作り直す。
#eval show CoreM Unit from do
  let base ← getEnv
  let ax := fun name type => Declaration.axiomDecl ⟨⟨name, [], type⟩, false⟩
  for count in [8, 16, 512, 1024] do
    let mut type := mkConst ``Nat
    let mut layers := #[]
    let original := mkConst `originalBox
    let mut value := original
    for _ in [:count] do
      layers := layers.push type
      type := mkApp (mkConst ``EtaBox) type
      value := mkProj ``EtaBox 0 value
    let .ok env := base.addDeclCore 0 10000 (ax `originalBox type) none | throwError "invalid box"
    let rebuild := fun leaf => layers.foldl (fun x t => mkApp2 (mkConst ``EtaBox.mk) t x) leaf
    let rebuilt := rebuild value
    for (label, a, b) in [("left", original, rebuilt), ("right", rebuilt, original),
                          ("wrong", original, rebuild (mkRawNatLit 0))] do
      let answer ← ofExceptKernelException (Kernel.isDefEq env {} a b)
      IO.println s!"BOXETA {count} {label} {answer}"
    let family := mkForall `x .default type (mkSort .one)
    let .ok env := env.addDeclCore 0 10000 (ax `boxOn family) none | throwError "invalid family"
    let index := mkApp (mkConst `boxOn)
    let .ok env := env.addDeclCore 0 10000 (ax `boxWitness (index original)) none
      | throwError "invalid witness"
    let decl := Declaration.defnDecl {
      name := `etaResult, levelParams := [], type := index rebuilt,
      value := mkConst `boxWitness, hints := .opaque, safety := .safe }
    let lower := (count / 8).toUSize
    for depth in [lower, lower + 1] do
      let result := match env.addDeclCore 0 depth decl none with
        | .ok _ => "ok"
        | .error .deepRecursion => "depth"
        | .error _ => "other"
      IO.println s!"BOXDEPTH {count} {depth} {result}"

-- 関数を n 回 η 展開した式を比較する。途中で左右の向きも交換する。
#eval show CoreM Unit from do
  let base ← getEnv
  let n := mkConst ``Nat
  let arrow := fun a b => mkForall `x .default a b
  let ax := fun name type => Declaration.axiomDecl ⟨⟨name, [], type⟩, false⟩
  for count in [4, 8, 16, 512] do
    let indices := List.range count
    let type := indices.foldl (fun t _ => arrow n t) n
    let fn := mkConst `etaFn
    let .ok env := base.addDeclCore 0 10000 (ax `etaFn type) none | throwError "invalid function"
    let args := indices.reverse.map mkBVar
    let expand := fun (xs : List Expr) => indices.foldl (fun t _ => mkLambda `x .default n t) (mkAppN fn xs.toArray)
    let expanded := expand args
    for (label, a, b) in [("left", expanded, fn), ("right", fn, expanded),
                           ("wrong", expand args.reverse, fn)] do
      let answer ← ofExceptKernelException (Kernel.isDefEq env {} a b)
      IO.println s!"ETADEEP {count} {label} {answer}"
    let .ok env := env.addDeclCore 0 10000 (ax `etaOn (arrow type (mkSort .one))) none
      | throwError "invalid index"
    let onFn := mkApp (mkConst `etaOn)
    let .ok env := env.addDeclCore 0 10000 (ax `etaWitness (onFn fn)) none
      | throwError "invalid witness"
    let decl := Declaration.defnDecl {
      name := `etaResult, levelParams := [], type := onFn expanded,
      value := mkConst `etaWitness, hints := .opaque, safety := .safe }
    let limits : List USize := if count == 512 then [1, 64, 65, 256] else [1, 2, 3, 256]
    for depth in limits do
      let result := match env.addDeclCore 0 depth decl none with
        | .ok _ => "ok"
        | .error .deepRecursion => "depth"
        | .error _ => "other"
      IO.println s!"ETADEPTH {count} {depth} {result}"

private def tower (f : Name) (count : Nat) (base : Expr) : Expr :=
  (List.range count).foldl (fun t _ => mkProj ``ProbeWrap 0 (mkApp (mkConst f) t)) base

#eval show CoreM Unit from do
  let env ← getEnv
  for count in [16, 1024, 2048, 4096] do
    let result := Kernel.isDefEq env {} (tower ``boxA count (mkRawNatLit 0))
      (tower ``boxB count (mkConst ``Nat.zero))
    let answer := match result with
      | .ok b => toString b
      | .error .deepRecursion => "depth"
      | .error _ => "other"
    IO.println s!"PROJ {count} {answer}"

#eval show CoreM Unit from do
  let env ← getEnv
  for f in [``passNat, ``ignoreNat] do
    for count in [16, 256, 512, 1024] do
      let wrap := fun (base : Expr) => (List.range count).foldl (fun t _ => mkApp (mkConst f) t) base
      for (label, rhs) in [("same", mkConst ``Nat.zero), ("different", mkRawNatLit 1)] do
        let result := Kernel.isDefEq env {} (wrap (mkRawNatLit 0)) (wrap rhs)
        let answer := match result with
          | .ok b => toString b
          | .error .deepRecursion => "depth"
          | .error _ => "other"
        IO.println s!"CALL {f} {count} {label} {answer}"
