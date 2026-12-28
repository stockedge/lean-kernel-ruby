-- mkDeepNat は公式テスト kernelMaxRecDepth.lean の定義を使用。
private def outcome : Except Kernel.Exception Environment → String
  | .ok _ => "ok"
  | .error .deepRecursion => "depth"
  | .error .deterministicTimeout => "timeout"
  | .error .interrupted => "interrupt"
  | .error _ => "other"

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let ax := Declaration.axiomDecl ⟨⟨`beatProbe, [], n⟩, false⟩
  -- 別スレッドでゼロから開始し、同じ環境に対する各試行の累計を観測する。
  let limits : List USize := [1, 1, 2, 4, 0, 5, 7]
  let results := (Task.spawn (prio := .dedicated) fun _ =>
    limits.map fun b => outcome (env.addDeclCore b 0 ax none)).get
  for b in limits, result in results do
    IO.println s!"SHARED {b} {result}"
  for count in [0, 1, 15, 512, 8000] do
    let decl := Declaration.defnDecl {
      name := `beatProbe, levelParams := [], type := n, value := mkDeepNat count,
      hints := .opaque, safety := .safe }
    for b in [3 * count + 2, 3 * count + 3] do
      let result := (Task.spawn (prio := .dedicated) fun _ =>
        outcome (env.addDeclCore b.toUSize 100000 decl none)).get
      IO.println s!"FRESH {count} {b} {result}"
  for count in [32, 512] do
    let n := mkConst ``Nat
    let mut type := n
    let mut value := mkBVar (count - 1)
    for _ in [:count] do
      type := mkForall `x .default n type
      value := mkLambda `x .default n value
    let decl := Declaration.defnDecl {
      name := `deepBinder, levelParams := [], type, value,
      hints := .opaque, safety := .safe }
    IO.println s!"BINDER {count} 1 {outcome (env.addDeclCore 0 1 decl none)}"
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
