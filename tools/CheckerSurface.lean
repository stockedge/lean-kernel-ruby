import Lean

open Lean

@[extern "lean_ruby_checker_surface_check"]
opaque nativeCheckCode (env : @& Kernel.Environment) (term : @& Expr) (mode : UInt8) : UInt8

@[extern "lean_ruby_checker_surface_is_prop"]
opaque nativeIsPropCode (env : @& Kernel.Environment) (term : @& Expr) : UInt8

@[extern "lean_ruby_checker_surface_ensure_sort"]
opaque nativeEnsureSortCode (env : @& Kernel.Environment) (term expected : @& Expr) : UInt8

private def checkRow (env : Kernel.Environment) (label : String) (term : Expr) (mode : UInt8) : IO Unit :=
  IO.println s!"SURFACE check-{label} {nativeCheckCode env term mode}"

private def propRow (env : Kernel.Environment) (label : String) (term : Expr) : IO Unit :=
  IO.println s!"SURFACE prop-{label} {nativeIsPropCode env term}"

private def sortRow (env : Kernel.Environment) (label : String) (term expected : Expr) : IO Unit :=
  IO.println s!"SURFACE sort-{label} {nativeEnsureSortCode env term expected}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let base := env.toKernelEnv
  let imaxDecl := Declaration.axiomDecl {
    name := `imaxProp, levelParams := [], type := mkSort (.imax (.succ .zero) .zero), isUnsafe := false
  }
  let .ok withImax := base.addDeclCore 0 10000 imaxDecl none | throw <| IO.userError "imax proposition declaration rejected"
  let aliasDecl := Declaration.defnDecl {
    name := `sortAlias, levelParams := [], type := mkSort .one, value := mkSort .zero,
    hints := .regular 0, safety := .safe, all := [`sortAlias]
  }
  let .ok kenv := withImax.addDeclCore 0 10000 aliasDecl none | throw <| IO.userError "sort alias declaration rejected"
  let orphan := Expr.sort (.param `u)
  let badApp := mkApp (mkConst ``Nat.succ) (mkConst ``True.intro)
  checkRow kenv "default-unknown-universe" orphan 0
  checkRow kenv "empty-list-unknown-universe" orphan 1
  checkRow kenv "matching-list-unknown-universe" orphan 2
  checkRow kenv "other-list-unknown-universe" orphan 3
  checkRow kenv "default-bad-application" badApp 0
  checkRow kenv "matching-list-bad-application" badApp 2

  propRow kenv "true-type" (mkConst ``True)
  propRow kenv "true-proof" (mkConst ``True.intro)
  propRow kenv "nat-type" (mkConst ``Nat)
  propRow kenv "nat-value" (mkConst ``Nat.zero)
  propRow kenv "imax-zero" (mkConst `imaxProp)
  propRow kenv "bad-application" badApp

  sortRow kenv "literal" (mkSort .zero) (mkSort .zero)
  sortRow kenv "reducible-alias" (mkConst `sortAlias) (mkSort .zero)
  sortRow kenv "non-sort" (mkConst ``Nat) (mkSort .zero)
