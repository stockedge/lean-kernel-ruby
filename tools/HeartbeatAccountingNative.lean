import Lean
open Lean

@[extern "lean_ruby_measure_expr_equal_budgeted"]
opaque measureBudgeted (left right : @& Expr) (budget : USize) : UInt64

@[extern "lean_ruby_data_value_same"]
opaque dataValueSame (left right : @& DataValue) : Bool

@[extern "lean_ruby_fresh_missing_data"]
opaque freshMissingData (seed : USize) : DataValue

@[extern "lean_ruby_measure_expr_equal"]
opaque measureOrdinary (left right : @& Expr) : UInt64

@[extern "lean_ruby_infer_with_limits"]
opaque inferWithLimits (env : @& Kernel.Environment) (term : @& Expr) (maxHeartbeats : USize)
  (cancelTk? : @& Option IO.CancelToken) : UInt64

@[extern "lean_ruby_check_with_limits"]
opaque checkWithLimits (env : @& Kernel.Environment) (term : @& Expr) (maxHeartbeats : USize) : UInt8

@[extern "lean_ruby_infer_cumulative_pair"]
opaque inferCumulativePair (env : @& Kernel.Environment) (first second : @& Expr) (maxHeartbeats : USize) : UInt64

@[extern "lean_ruby_infer_cancel_after_limit"]
opaque inferCancelAfterLimit (env : @& Kernel.Environment) (first second : @& Expr) (maxHeartbeats : USize)
  (cancelTk : @& IO.CancelToken) : UInt64

@[extern "lean_ruby_defeq_with_limits"]
opaque defeqWithLimits (env : @& Kernel.Environment) (left right : @& Expr) (maxHeartbeats : USize) : UInt8

@[extern "lean_ruby_whnf_with_limits"]
opaque whnfWithLimits (env : @& Kernel.Environment) (term : @& Expr) (maxHeartbeats : USize)
  (cancelTk? : @& Option IO.CancelToken) : UInt8

private def lam (name : Name) : Expr :=
  Expr.lam name (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default

private def emit (label : String) (packed : UInt64) : IO Unit := do
  IO.println s!"HB_NATIVE {label} {packed.toNat}"

private def emitSystem (label : String) (packed : UInt64) : IO Unit := do
  IO.println s!"SYS_NATIVE {label} {(packed &&& 255).toNat} {(packed >>> 8).toNat}"

private def emitPlacement (kind label : String) (status : UInt8) : IO Unit := do
  IO.println s!"{kind}_NATIVE {label} {status.toNat}"

private def emitCumulative (packed : UInt64) : IO Unit := do
  let firstStatus := (packed &&& 255).toNat
  let firstDelta := ((packed >>> 8) &&& 255).toNat
  let secondStatus := ((packed >>> 16) &&& 255).toNat
  let secondDelta := ((packed >>> 24) &&& 255).toNat
  IO.println s!"SYS_NATIVE cumulative-first {firstStatus} {firstDelta}"
  IO.println s!"SYS_NATIVE cumulative-second {secondStatus} {secondDelta}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  if (← IO.getEnv "MINILEAN_HEARTBEAT_METADATA_ONLY") == some "1" then
    let leftData := DataValue.ofSyntax Syntax.missing
    let rightData := DataValue.ofSyntax (Syntax.atom SourceInfo.none "x")
    let leftBody := Expr.mdata (KVMap.empty.insert `probe leftData) (Expr.sort Level.zero)
    let rightBody := Expr.mdata (KVMap.empty.insert `probe rightData) (Expr.sort Level.zero)
    let left := Expr.lam `x (Expr.sort Level.zero) leftBody BinderInfo.default
    let right := Expr.lam `y (Expr.sort Level.zero) rightBody BinderInfo.default
    emit "metadata-missing-syntax-budget-10" (measureBudgeted left right 10)
    emit "metadata-missing-syntax-budget-8" (measureBudgeted left right 8)
    let namedLeft := Expr.lam `x (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax
        (Syntax.node SourceInfo.none (Name.str .anonymous "x") #[]))) (Expr.sort Level.zero)) BinderInfo.default
    let namedRight := Expr.lam `y (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax
        (Syntax.node SourceInfo.none (Name.str .anonymous "y") #[]))) (Expr.sort Level.zero)) BinderInfo.default
    emit "metadata-name-str" (measureBudgeted namedLeft namedRight 500)
    let sourceLeft := Expr.lam `x (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax
        (Syntax.atom (SourceInfo.synthetic ⟨1⟩ ⟨4⟩ true) "x"))) (Expr.sort Level.zero)) BinderInfo.default
    let sourceRight := Expr.lam `y (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax
        (Syntax.atom (SourceInfo.synthetic ⟨2⟩ ⟨5⟩ true) "x"))) (Expr.sort Level.zero)) BinderInfo.default
    emit "metadata-source-info" (measureBudgeted sourceLeft sourceRight 500)
    let numericLeft := Expr.lam `x (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax
        (Syntax.node SourceInfo.none (Name.num .anonymous 18446744073709551616) #[]))) (Expr.sort Level.zero)) BinderInfo.default
    let numericRight := Expr.lam `y (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax
        (Syntax.node SourceInfo.none (Name.num .anonymous 18446744073709551617) #[]))) (Expr.sort Level.zero)) BinderInfo.default
    emit "metadata-name-num" (measureBudgeted numericLeft numericRight 500)
    let nestedSyntaxLeft := Syntax.node SourceInfo.none (Name.str .anonymous "outer") #[
      Syntax.node SourceInfo.none (Name.str .anonymous "inner") #[Syntax.atom SourceInfo.none "a"],
      Syntax.atom SourceInfo.none "b"]
    let nestedSyntaxRight := Syntax.node SourceInfo.none (Name.str .anonymous "outer") #[
      Syntax.node SourceInfo.none (Name.str .anonymous "inner") #[Syntax.atom SourceInfo.none "a"],
      Syntax.atom SourceInfo.none "c"]
    let nestedSyntaxExprLeft := Expr.lam `x (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax nestedSyntaxLeft)) (Expr.sort Level.zero)) BinderInfo.default
    let nestedSyntaxExprRight := Expr.lam `y (Expr.sort Level.zero)
      (Expr.mdata (KVMap.empty.insert `probe (DataValue.ofSyntax nestedSyntaxRight)) (Expr.sort Level.zero)) BinderInfo.default
    emit "metadata-nested-array" (measureBudgeted nestedSyntaxExprLeft nestedSyntaxExprRight 500)
    let sourceRootLeft := Expr.mdata (KVMap.empty.insert `key (DataValue.ofSyntax
      (Syntax.atom SourceInfo.none "é"))) (Expr.sort Level.zero)
    let sourceRootRight := Expr.mdata (KVMap.empty.insert `key (DataValue.ofSyntax
      (Syntax.atom (SourceInfo.synthetic ⟨1⟩ ⟨4⟩ true) "é"))) (Expr.sort Level.zero)
    emit "metadata-source-root-budget-16" (measureBudgeted sourceRootLeft sourceRootRight 16)
    emit "metadata-source-root-budget-17" (measureBudgeted sourceRootLeft sourceRootRight 17)
    let distinctMissingLeft := freshMissingData 0
    let distinctMissingRight := freshMissingData 1
    IO.println s!"HB_META distinct-missing-pointer {!(dataValueSame distinctMissingLeft distinctMissingRight)}"
    let distinctMissingExprLeft := Expr.mdata (KVMap.empty.insert `probe distinctMissingLeft) (Expr.sort Level.zero)
    let distinctMissingExprRight := Expr.mdata (KVMap.empty.insert `probe distinctMissingRight) (Expr.sort Level.zero)
    emit "metadata-distinct-missing-budget-2" (measureBudgeted distinctMissingExprLeft distinctMissingExprRight 2)
    emit "metadata-distinct-missing-budget-3" (measureBudgeted distinctMissingExprLeft distinctMissingExprRight 3)
    emit "metadata-distinct-missing-budget-4" (measureBudgeted distinctMissingExprLeft distinctMissingExprRight 4)
    emit "metadata-distinct-missing-budget-5" (measureBudgeted distinctMissingExprLeft distinctMissingExprRight 5)
    let sharedMissing := freshMissingData 2
    let sharedMissingExpr := Expr.mdata (KVMap.empty.insert `probe sharedMissing) (Expr.sort Level.zero)
    emit "metadata-shared-expression-budget-0" (measureBudgeted sharedMissingExpr sharedMissingExpr 0)
    return
  let env ← importModules #[{ module := `Lean }] {}
  let kenv := env.toKernelEnv
  let left := lam `x
  let right := lam `y
  let nestedLeft := Expr.app (Expr.const `f []) left
  let nestedRight := Expr.app (Expr.const `f []) right
  let mismatchA := Expr.app (Expr.const `f []) (Expr.const `A [])
  let mismatchB := Expr.app (Expr.const `f []) (Expr.const `B [])
  emit "binder-budget-1" (measureBudgeted left right 1)
  emit "binder-budget-0" (measureBudgeted left right 0)
  emit "nested-budget-1" (measureBudgeted nestedLeft nestedRight 1)
  emit "hash-budget-0" (measureBudgeted mismatchA mismatchB 0)
  emit "ordinary-binder" (measureOrdinary left right)
  emit "ordinary-nested" (measureOrdinary nestedLeft nestedRight)
  emit "ordinary-hash" (measureOrdinary mismatchA mismatchB)

  let loose := mkBVar 0
  let valid := mkConst ``Nat
  let validSort := mkSort Level.zero
  let cancelled ← IO.CancelToken.new
  cancelled.set
  IO.setNumHeartbeats 0
  emitSystem "loose" (inferWithLimits kenv loose 1 none)
  IO.setNumHeartbeats 0
  emitSystem "loose-cancelled" (inferWithLimits kenv loose 1 (some cancelled))
  IO.setNumHeartbeats 0
  emitSystem "valid-cancelled" (inferWithLimits kenv valid 1 (some cancelled))
  IO.setNumHeartbeats 0
  emitSystem "valid-heartbeat" (inferWithLimits kenv valid 1 none)
  IO.setNumHeartbeats 0
  emitSystem "valid-sort" (inferWithLimits kenv validSort 1 none)
  emitCumulative (inferCumulativePair kenv valid (mkConst ``Bool) 1)
  IO.setNumHeartbeats 0
  emitSystem "cancel-at-limit" (inferCancelAfterLimit kenv valid (mkConst ``Bool) 1 cancelled)

  let alphaLeft := Expr.lam `x (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default
  let alphaRight := Expr.lam `y (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default
  let nestedLeft := Expr.lam `x (Expr.sort Level.zero)
    (Expr.lam `z (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) BinderInfo.default
  let nestedRight := Expr.lam `y (Expr.sort Level.zero)
    (Expr.lam `w (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) BinderInfo.default
  let betaLeft := Expr.lam `x (Expr.sort Level.zero)
    (Expr.app (Expr.lam `z (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) (Expr.bvar 0))
    BinderInfo.default
  let domainLeft := Expr.lam `x
    (Expr.forallE `a (Expr.sort Level.zero) (Expr.sort Level.zero) BinderInfo.default)
    (Expr.bvar 0) BinderInfo.default
  let domainRight := Expr.lam `y
    (Expr.forallE `b (Expr.sort Level.zero) (Expr.sort Level.zero) BinderInfo.default)
    (Expr.bvar 0) BinderInfo.default
  let mixedLeft := Expr.lam `x (Expr.sort Level.zero)
    (Expr.lam `z (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) BinderInfo.default
  let mixedRight := Expr.lam `y (Expr.sort Level.zero)
    (Expr.forallE `z (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) BinderInfo.default
  let mdataLeft := Expr.mdata (KVMap.empty.insert `probe (DataValue.ofBool true)) (Expr.sort Level.zero)
  let mdataRight := Expr.mdata (KVMap.empty.insert `probe (DataValue.ofBool false)) (Expr.sort Level.zero)
  for (label, lhs, rhs) in [("alpha", alphaLeft, alphaRight), ("nested-alpha", nestedLeft, nestedRight),
                            ("beta-equivalent", betaLeft, alphaRight), ("domain-alpha", domainLeft, domainRight),
                            ("mixed-lam-pi", mixedLeft, mixedRight), ("mdata", mdataLeft, mdataRight)] do
    for limit in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] do
      emitPlacement "DEFEQ" s!"{label}-{limit}" (defeqWithLimits kenv lhs rhs (USize.ofNat limit))

  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let eqRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) nat zero
  let subtypePred := Expr.lam `n nat
    (mkApp3 (mkConst ``Eq [Level.one]) nat (Expr.bvar 0) (Expr.bvar 0)) BinderInfo.default
  let subtypeVal := mkApp4 (mkConst ``Subtype.mk [Level.one]) nat subtypePred zero eqRefl
  let subtypeValueProjection := Expr.proj ``Subtype 0 subtypeVal
  let subtypeProofProjection := Expr.proj ``Subtype 1 subtypeVal
  let metadataProofProjection := Expr.mdata (KVMap.empty.insert `probe (DataValue.ofBool true)) subtypeProofProjection
  let inferredCases := [
    ("metadata-sort", Expr.mdata (KVMap.empty.insert `probe (DataValue.ofBool true)) (Expr.sort Level.zero)),
    ("metadata-application", Expr.mdata (KVMap.empty.insert `probe (DataValue.ofBool true)) (Expr.app (mkConst ``Nat.succ) zero)),
    ("dependent-value-projection", subtypeValueProjection),
    ("dependent-proof-projection", subtypeProofProjection),
    ("metadata-dependent-projection", metadataProofProjection)
  ]
  for (label, term) in inferredCases do
    for limit0 in List.range 64 do
      let limit := limit0 + 1
      emitPlacement "INFER" s!"{label}-{limit}" ((inferWithLimits kenv term (USize.ofNat limit) none &&& 255).toUInt8)
      emitPlacement "CHECK" s!"{label}-{limit}" (checkWithLimits kenv term (USize.ofNat limit))

  let projectedLeft := Expr.proj ``Subtype 0 subtypeVal
  let subtypeValRaw := mkApp4 (mkConst ``Subtype.mk [Level.one]) nat subtypePred (mkRawNatLit 0) eqRefl
  let projectedRight := Expr.proj ``Subtype 0 subtypeValRaw
  let projectedProofLeft := Expr.proj ``Subtype 1 subtypeVal
  let projectedProofRight := Expr.proj ``Subtype 1 subtypeValRaw
  let defeqCases := [
    ("dependent-projection-value", projectedLeft, projectedRight),
    ("dependent-projection-proof", projectedProofLeft, projectedProofRight),
    ("metadata-dependent-projection", Expr.mdata (KVMap.empty.insert `probe (DataValue.ofBool true)) projectedProofLeft, projectedProofRight)
  ]
  for (label, lhs, rhs) in defeqCases do
    for limit0 in List.range 64 do
      let limit := limit0 + 1
      emitPlacement "DEFEQ" s!"{label}-{limit}" (defeqWithLimits kenv lhs rhs (USize.ofNat limit))

  let fastSort := mkSort Level.zero
  let fastNat := mkRawNatLit 12
  for (label, term) in [("sort", fastSort), ("literal", fastNat), ("constant", valid)] do
    emitPlacement "WHNF" s!"{label}-cancelled" (whnfWithLimits kenv term 1 (some cancelled))
  emitPlacement "WHNF" "constant-limit-1" (whnfWithLimits kenv valid 1 none)

  let motive := Expr.lam `n (mkConst ``Nat) (mkConst ``Nat) BinderInfo.default
  let zeroBranch := mkConst ``Nat.zero
  let succBranch := Expr.lam `n (mkConst ``Nat)
    (Expr.lam `ih (mkConst ``Nat) (Expr.app (mkConst ``Nat.succ) (Expr.bvar 0)) BinderInfo.default)
    BinderInfo.default
  let recBase := Expr.app
    (Expr.app
      (Expr.app (mkConst ``Nat.rec [Level.succ Level.zero]) motive)
      zeroBranch)
    succBranch
  let recTermRaw := Expr.app recBase (mkRawNatLit 0)
  let recTermCtor := Expr.app recBase zeroBranch
  for limit in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] do
    emitPlacement "REC" s!"nat-rec-raw-{limit}" (whnfWithLimits kenv recTermRaw (USize.ofNat limit) none)
    emitPlacement "REC" s!"nat-rec-ctor-{limit}" (whnfWithLimits kenv recTermCtor (USize.ofNat limit) none)
