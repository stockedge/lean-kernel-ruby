import Lean.CoreM
open Lean
def passNat (x : Nat) := x
def ignoreNat (_ : Nat) := 0
structure ProbeWrap where
  x : Nat
def boxA (n : Nat) : ProbeWrap := ⟨n⟩
def boxB (n : Nat) : ProbeWrap := ⟨n⟩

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
