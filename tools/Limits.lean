-- mkDeepNat は公式テスト kernelMaxRecDepth.lean の定義を使用。
private def outcome : Except Kernel.Exception Environment → String
  | .ok _ => "ok"
  | .error .deepRecursion => "depth"
  | .error .deterministicTimeout => "timeout"
  | .error .interrupted => "interrupt"
  | .error _ => "other"

#eval show CoreM Unit from do
  let env ← getEnv
  for count in [15, 16, 31, 32, 8000] do
    let decl := Declaration.defnDecl {
      name := `deep, levelParams := [], type := mkConst ``Nat, value := mkDeepNat count,
      hints := .opaque, safety := .safe }
    for depth in [1, 2, 256, 100000] do
      let result := env.addDeclCore 0 depth decl none
      IO.println s!"DEPTH {count} {depth} {outcome result}"
    if count == 8000 then
      for beats in [1, 10000000] do
        let result := env.addDeclCore beats 100000 decl none
        IO.println s!"BEATS {count} {beats} {outcome result}"
