import Lean

open Lean

private partial def encodeLevel : Level → Json
  | .zero => toJson (0 : Nat)
  | .succ child => Json.arr #[.str "succ", encodeLevel child]
  | .max left right => Json.arr #[.str "max", encodeLevel left, encodeLevel right]
  | .imax left right => Json.arr #[.str "imax", encodeLevel left, encodeLevel right]
  | .param name => Json.arr #[.str "param", toJson name.toString]
  | .mvar id => Json.arr #[.str "mvar", toJson id.name.toString]

@[extern "lean_ruby_level_helper_flags"]
opaque kernelLevelHelperFlags (level : @& Level) : UInt8

@[extern "lean_ruby_level_helper_offset"]
opaque kernelLevelHelperOffset (level : @& Level) : Level × Nat

@[extern "lean_ruby_level_helper_undef"]
opaque kernelLevelHelperUndef (level : @& Level) (allowed : @& List Name) : Option Name

@[extern "lean_ruby_level_helper_lt"]
opaque kernelLevelHelperLt (left right : @& Level) : UInt8

@[extern "lean_ruby_level_helper_misc"]
opaque kernelLevelHelperMisc (level : @& Level) : UInt8

@[extern "lean_ruby_level_helper_geq"]
opaque kernelLevelHelperGeq (left right : @& Level) : UInt8

@[extern "lean_ruby_level_helper_update_succ"]
opaque kernelLevelHelperUpdateSucc (level child : @& Level) : Level

@[extern "lean_ruby_level_helper_update_max"]
opaque kernelLevelHelperUpdateMax (level left right : @& Level) : Level

@[extern "lean_ruby_level_helper_lparams"]
opaque kernelLevelHelperLparams (names : @& List Name) : List Level

@[extern "lean_ruby_level_helper_for_each"]
opaque kernelLevelHelperForEach (level : @& Level) (stopAtMax : UInt8) : List Level

@[extern "lean_ruby_level_helper_replace_param"]
opaque kernelLevelHelperReplaceParam (level replacement : @& Level) : Level

unsafe def main : IO Unit := do
  let u := Level.param `u
  let v := Level.param `v
  let w := Level.param `w
  let zeroRight := Level.imax u .zero
  let levels : Array (String × Level) := #[
    ("zero", .zero), ("explicit-two", .succ (.succ .zero)),
    ("succ-param", .succ u), ("max-zero", .max .zero .zero),
    ("imax-zero-right", zeroRight), ("imax-zero-left", .imax .zero u),
    ("succ-max", .succ (.max u v)), ("mvar", .mvar ⟨`hole⟩)
  ]
  for (label, level) in levels do
    let flags := kernelLevelHelperFlags level
    let (base, amount) := kernelLevelHelperOffset level
    IO.println s!"LEVELHELP {label} {flags.toNat} {encodeLevel base |>.compress} {amount}"
  let undefCases : Array (String × Level × List Name) := #[
    ("left-first", .max u v, []), ("skip-left", .max u v, [`u]),
    ("all-allowed", .max u v, [`u, `v]), ("duplicate-allowed", .max u v, [`u, `u]),
    ("duplicate-occurrence", .max u u, []), ("imax-dropped-left", zeroRight, []),
    ("only-mvar", .mvar ⟨`hole⟩, []), ("nested-order", .imax (.max v u) w, [`v])
  ]
  for (label, level, allowed) in undefCases do
    let name := (kernelLevelHelperUndef level allowed).map Name.toString |>.getD "-"
    IO.println s!"LEVELUNDEF {label} {name}"
  let ltCases : Array (String × Level × Level) := #[
    ("parameter-name", u, v), ("parameter-name-reverse", v, u),
    ("successor-child", .succ u, .succ v),
    ("max-children", .max u v, .max u w),
    ("constructor-kind", .max u v, .imax u v),
    ("equal-shape", .max u v, .max u v),
    ("nested-succ-param", .max (.succ u) v, .max v (.succ u)),
    ("depth-first", .succ u, .max u v),
    ("explicit-depth", .succ (.succ .zero), .succ .zero)
  ]
  for (label, left, right) in ltCases do
    IO.println s!"LEVELLT {label} {(kernelLevelHelperLt left right).toNat}"

  let miscCases : Array (String × Level) := #[
    ("misc-zero", .zero), ("misc-one", .succ .zero),
    ("misc-param", u), ("misc-mvar", .mvar ⟨`hole⟩),
    ("misc-max", .max .zero (.succ u)), ("misc-imax", .imax u .zero)
  ]
  for (label, level) in miscCases do
    IO.println s!"LEVELMISC {label} {(kernelLevelHelperMisc level).toNat}"

  let geqCases : Array (String × Level × Level) := #[
    ("contains-param", .max u v, u), ("succ-offset", .succ u, u),
    ("zero-bottom", .max u v, .zero), ("reverse-false", u, .max u v),
    ("imax-split", .imax u v, v)
  ]
  for (label, left, right) in geqCases do
    IO.println s!"LEVELGEQ {label} {(kernelLevelHelperGeq left right).toNat}"

  let updates : Array (String × Level) := #[
    ("succ", kernelLevelHelperUpdateSucc (.succ u) v),
    ("max-simplifies", kernelLevelHelperUpdateMax (.max u v) .zero v),
    ("imax-simplifies", kernelLevelHelperUpdateMax (.imax u v) u (.succ v)),
    ("replace-param", kernelLevelHelperReplaceParam (.max u (.succ u)) (.succ v))
  ]
  for (label, level) in updates do
    IO.println s!"LEVELUPDATE {label} {encodeLevel level |>.compress}"

  let names := [`u, `v]
  let paramLevels := kernelLevelHelperLparams names
  IO.println s!"LEVELLPARAMS {Json.arr (paramLevels.toArray.map encodeLevel) |>.compress}"

  let visitTree := Level.max (Level.max u v) (.succ w)
  for stopAtMax in [false, true] do
    let visited := kernelLevelHelperForEach visitTree (if stopAtMax then 1 else 0)
    let label := if stopAtMax then "pruned" else "full"
    IO.println s!"LEVELVISIT {label} {Json.arr (visited.toArray.map encodeLevel) |>.compress}"
