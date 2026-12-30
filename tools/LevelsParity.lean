import Lean

open Lean

@[extern "lean_ruby_kernel_level_normalize"]
opaque kernelLevelNormalize (level : @& Level) : Level

@[extern "lean_ruby_kernel_level_instantiate_params"]
opaque kernelLevelInstantiateParams
  (level uValue vValue wValue : @& Level) : Level

@[extern "lean_ruby_kernel_level_relations"]
opaque kernelLevelRelations (left right : @& Level) : UInt8

@[extern "lean_ruby_kernel_level_equiv_over_heartbeat_limit"]
opaque kernelLevelEquivOverHeartbeatLimit (left right : @& Level) : UInt8

@[extern "lean_ruby_kernel_expr_defeq_with_heartbeat_limit"]
opaque kernelExprDefEqWithHeartbeatLimit
  (env : @& Kernel.Environment) (left right : @& Expr) (maxHeartbeat : UInt64) : UInt8

private partial def encodeLevel : Level → Json
  | .zero => toJson (0 : Nat)
  | .succ u => Json.arr #[.str "succ", encodeLevel u]
  | .max u v => Json.arr #[.str "max", encodeLevel u, encodeLevel v]
  | .imax u v => Json.arr #[.str "imax", encodeLevel u, encodeLevel v]
  | .param n => Json.arr #[.str "param", toJson n.toString]
  | .mvar id => Json.arr #[.str "mvar", toJson id.name.toString]

unsafe def main : IO Unit := do
  let u := Level.param `u
  let v := Level.param `v
  let w := Level.param `w
  let holeU := Level.mvar ⟨`u⟩
  let holeV := Level.mvar ⟨`v⟩
  let complexNames : Array Name := #[
    `a, `z, `a.a, .num `a 2, .num `a 10, .str .anonymous "a.b",
    .str `a "2", .str .anonymous "", .str .anonymous "λ", .num .anonymous 3
  ]
  let atoms : Array Level := #[
    .zero, .one, .succ .one, u, v, w, .succ u,
    .imax u v, .max u v, holeU, holeV, .succ holeU, .imax holeU u, .max u holeV
  ] ++ complexNames.map Level.param ++ #[Level.mvar ⟨.num `a 2⟩]
  let mut levels := atoms
  for i in [:atoms.size] do
    let a := atoms[i]!
    let b := atoms[(i * 5 + 3) % atoms.size]!
    levels := levels.push (.max a b) |>.push (.imax a b) |>.push (.succ (.max a b))
  let mut leftImaxChain := Level.param (.num `deep 0)
  for i in [:24] do
    leftImaxChain := .imax leftImaxChain (.param (.num `deep (i + 1)))
  let mut rightImaxChain := Level.param (.num `tail 24)
  for i in [:24] do
    rightImaxChain := .imax (.param (.num `tail (23 - i))) rightImaxChain
  for level in [
    .imax u (.max v w), .max (.imax u v) (.imax v w), .imax u (.imax v w),
    .imax (.max u v) w, .succ (.imax u v), .max (.succ u) (.succ v),
    .max (.imax holeU v) (.imax u holeV), .imax (.max u holeU) (.max v holeV),
    leftImaxChain, rightImaxChain, .max leftImaxChain rightImaxChain
  ] do
    levels := levels.push level
  -- Preserve both the raw constructor and the smart-constructor result.
  -- mkLevelIMax' u 1 is a direct Max, while raw Level.imax u 1 reaches the
  -- kernel normalizer's IMax branch and can normalize to a different tree.
  levels := levels.push (.imax u .one) |>.push (mkLevelIMax' u .one)

  let env ← mkEmptyEnvironment
  let budgetedAxiom : Declaration := .axiomDecl {
    name := `Budgeted
    levelParams := [`u]
    type := mkSort (.succ u)
    isUnsafe := false
  }
  let .ok env := env.addDeclCore 1000 1000 budgetedAxiom none false
    | throw <| IO.userError "could not install Budgeted test axiom"
  let kernelEnv := env.toKernelEnv
  let mut result := #[]
  for a in levels do
    let mut pairs := #[]
    for b in levels do
      let .ok eq := Kernel.isDefEq env {} (mkSort a) (mkSort b)
        | throw <| IO.userError "Kernel.isDefEq failed"
      pairs := pairs.push <| Json.arr #[
        toJson (kernelLevelRelations a b).toNat, toJson eq,
        toJson (Level.geq a b), toJson (Level.geq b a)
      ]
    result := result.push <| Json.arr #[encodeLevel a, encodeLevel a.normalize,
      encodeLevel (kernelLevelNormalize a), .arr pairs]
  IO.println ("LEVELPARITY " ++ (Json.arr result).compress)
  -- Check parameter instantiation after construction, including replacements
  -- that change the zero/positive status used by IMax simplification.
  let substLevels : Array Level := #[
    .imax u v, .max u v, .succ (.imax u v),
    .imax (.max u v) (.succ v), .max (.imax u .zero) (.imax v .one),
    .imax u (.max v w), .succ (.succ (.imax (.max u w) v))
  ]
  let substVectors : Array (Level × Level × Level) := #[
    (.zero, .zero, .zero), (.one, .zero, .succ .zero),
    (.succ (.succ .zero), .max .zero (.succ .zero), .imax v .zero),
    (.max v (.succ .zero), .imax w .zero, .succ (.max .zero w)),
    (v, .succ u, .imax v w)
  ]
  let mut substRows := #[]
  for level in substLevels do
    for (uValue, vValue, wValue) in substVectors do
      let instantiated := level.instantiateParams [`u, `v, `w] [uValue, vValue, wValue]
      let kernelInstantiated := kernelLevelInstantiateParams level uValue vValue wValue
      substRows := substRows.push <| Json.arr #[
        encodeLevel level, encodeLevel uValue, encodeLevel vValue,
        encodeLevel wValue, encodeLevel instantiated, encodeLevel kernelInstantiated,
        encodeLevel instantiated.normalize, encodeLevel (kernelLevelNormalize kernelInstantiated)
      ]
  IO.println ("LEVELSUBST " ++ (Json.arr substRows).compress)
  IO.println s!"LEVELBUDGET same {kernelLevelEquivOverHeartbeatLimit u u}"
  IO.println s!"LEVELBUDGET raw-imax-smart-max {kernelLevelEquivOverHeartbeatLimit (Level.imax u .one) (mkLevelIMax' u .one)}"
  let rawMax := Level.max u .zero
  let sortLeft := mkSort rawMax
  let sortRight := mkSort u
  let constLeft := mkConst `Budgeted [rawMax]
  let constRight := mkConst `Budgeted [u]
  for limit in [1, 2, 3, 4, 5, 6] do
    let sortResult := kernelExprDefEqWithHeartbeatLimit kernelEnv sortLeft sortRight limit
    let constResult := kernelExprDefEqWithHeartbeatLimit kernelEnv constLeft constRight limit
    IO.println s!"LEVELDEFBUDGET sort {limit} {sortResult}"
    IO.println s!"LEVELDEFBUDGET const {limit} {constResult}"
