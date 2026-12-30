-- mkDeepNat は公式テスト kernelMaxRecDepth.lean の定義を使用。
private def outcome : Except Kernel.Exception Environment → String
  | .ok _ => "ok"
  | .error .deepRecursion => "depth"
  | .error .deterministicTimeout => "timeout"
  | .error .interrupted => "interrupt"
  | .error (.declTypeMismatch ..) => "mismatch"
  | .error (.other msg) => msg
  | .error _ => "other"

#eval show CoreM Unit from do
  let env ← getEnv
  let decl := Declaration.defnDecl {
    name := `wideBudget, levelParams := [], type := mkConst ``Nat, value := mkDeepNat 48,
    hints := .opaque, safety := .safe }
  for (beats, depth) in ([(0, 2^60 + 1), (0, 2^64), (0, 2^64 + 1),
                          (2^64, 0), (2^64 + 1, 0)] : List (Nat × Nat)) do
    let result := env.addDeclCore beats.toUSize depth.toUSize decl none
    IO.println s!"WIDE {beats} {depth} {outcome result}"

-- Nat.add の引数には borrowed 注釈が付く。注釈の影響を分けて測る。
structure OffsetFn where
  fn : Nat → Nat
structure OffsetNat where
  val : Nat

axiom combine : Nat → Nat → Nat
axiom ProbeProp : Prop
axiom ProbeLevel.{u} : Type u
def ProbeErase.{u} (_ : Type u) : Type := Nat
def ProbeEraseAlias.{u} (a : Type u) : Type := ProbeErase a
axiom levelWitness.{u} : ProbeLevel.{u}
axiom ProbeAt.{u} : Nat → Type u
axiom atWitness.{u} : ProbeAt.{u} Nat.zero
axiom numWitness.{u} : ProbeAt.{u} 0
axiom probeMap : Nat → Nat
axiom ProbeOn : (Nat → Nat) → Type
axiom plainMap : ProbeOn probeMap
axiom expandedMap : ProbeOn (fun x => probeMap x)

def ProbeFn (_ : Nat) : Type := Nat → Nat
axiom useProbeFn (i : Nat) : ProbeFn i → Nat
def ProbeOuter (i : Nat) : Type := ProbeFn i
def ProbeAlias := ProbeOuter
def ProbeArrow : Type := Nat → Nat
def ProbeNat : Type := Nat
def ProbeNamedArrow : Type := ProbeNat → ProbeNat
def ProbeConstant (_ : Nat) : Type := ProbeArrow

structure ProbeTypes where
  first : Type
  second : Type

structure ProbeHolder where
  item : ProbeTypes

structure HeartbeatPair where
  first : Nat
  second : Nat

def heartbeatAlias : Nat := Nat.succ 0

axiom probePair : ProbeTypes
axiom otherPair : ProbeTypes
axiom IndexedByPair : ProbeTypes → Type
axiom pairWitness : IndexedByPair probePair
axiom firstWitness : probePair.first
noncomputable def pairAlias := probePair
def concretePair : ProbeTypes := ⟨Nat, Nat⟩
def namedPair : ProbeTypes := ⟨ProbeNat, ProbeNat⟩
def mixedPair : ProbeTypes := ⟨ProbeNat, Nat⟩
def differentTail : ProbeTypes := ⟨Nat, Nat → Nat⟩
def differentHead : ProbeTypes := ⟨Nat → Nat, Nat⟩

inductive ProbeK : Nat → Prop where
  | intro : ProbeK Nat.zero
axiom probeKProof : ProbeK Nat.zero
structure ProbeBox where
  value : Nat
axiom probeBox : ProbeBox

structure ProbeUnit where
def UnitAlias := ProbeUnit
axiom unitA : ProbeUnit
axiom unitB : UnitAlias
axiom unitC : UnitAlias
axiom UnitIndex : UnitAlias → Type

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let x := mkBVar 0
  let z := mkRawNatLit 0
  let succ := mkApp (mkConst ``Nat.succ) z
  let twice := fun a => mkApp2 (mkConst ``combine) a a
  let fn := mkForall `x .default n n
  let kMotive := mkLambda `i .default n
    (mkLambda `h .default (mkApp (mkConst ``ProbeK) x) (mkSort .one))
  let kType := mkApp3 (mkConst ``ProbeK.rec [.succ .one]) kMotive fn (mkConst ``Nat.zero)
  let boxType := mkApp2 (mkConst ``ProbeBox.rec [.succ .one])
    (mkLambda `b .default (mkConst ``ProbeBox) (mkSort .one)) (mkLambda `v .default n fn)
  let id := mkLambda `x .default n x
  let plain := mkConst ``probeMap
  let expanded := mkLambda `x .default n (mkApp plain x)
  let letx := fun a b => mkLet `x n a b
  let depType := mkForall `a .default (mkSort .one) (mkForall `x .default x (mkBVar 1))
  let depId := mkLambda `a .default (mkSort .one) (mkLambda `x .default x x)
  let tag := fun e => Expr.mdata ⟨[(`flag, .ofBool true)]⟩ e
  let combinePair := fun a b => mkApp2 (mkConst ``combine) a b
  let next := mkApp (mkConst ``Nat.succ) x
  let useLocal := fun body => mkApp (mkLambda `x .default n body) z
  let useProbe := fun i f => mkApp2 (mkConst ``useProbeFn) i f
  let firstCall := useProbe x id
  let secondCall := fun i => useLocal (useProbe i (mkLambda `x .default n z))
  let scopedPair := fun label a b => (label, fn, mkLambda `i .default n (combinePair a b))
  let tagged := tag (tag succ)
  let p := mkConst ``ProbeProp
  let identity := fun a => (mkForall `x .default a a, mkLambda `x .default a x)
  let useFn := fun domain =>
    (mkForall `f .default domain n, mkLambda `f .default domain (mkApp x z))
  let callFn := fun label domain => (label, (useFn domain).1, (useFn domain).2)
  let letFn := mkLet `T (mkSort .one) fn x
  let wrapped := mkLet `unused n z letFn
  let dependent := mkLet `F (mkSort .one) fn (mkLet `T (mkSort .one) x x)
  let betaFn := mkApp (mkLambda `T .default (mkSort .one) x) fn
  let callBoth := fun label (a b : Expr) =>
    let body := combinePair (mkApp (mkBVar 1) z) (mkApp x z)
    (label, mkForall `f .default a (mkForall `g .default b n),
      mkLambda `f .default a (mkLambda `g .default b body))
  let firstType := mkLambda `T .default (mkSort .one) (mkLambda `U .default (mkSort .one) (mkBVar 1))
  let calls := combinePair (mkApp x z) (mkApp x (mkRawNatLit 1))
  let scopedCalls := fun label (domain : Expr) (innerFirst : Bool) =>
    let outer := mkApp x z
    let inner := useLocal (mkApp (mkBVar 1) (mkRawNatLit 1))
    let body := if innerFirst then combinePair inner outer else combinePair outer inner
    (label, mkForall `i .default n (mkForall `f .default domain n),
      mkLambda `i .default n (mkLambda `f .default domain body))
  let openLet := letx x fn
  let openBeta := mkApp (mkLambda `i .default n fn) x
  let bool := mkConst ``Bool
  let chooseType := fun a b c =>
    mkApp4 (mkConst ``Bool.rec [.succ .one]) (mkLambda `b .default bool (mkSort .one)) a b c
  let on := mkConst ``Bool.true
  let off := mkConst ``Bool.false
  let natMotive := mkLambda `i .default n (mkSort .one)
  let carry := mkLambda `i .default n (mkLambda `ih .default (mkSort .one) x)
  let natType := fun i => mkApp4 (mkConst ``Nat.rec [.succ .one]) natMotive fn carry i
  let types := mkApp2 (mkConst ``ProbeTypes.mk) fn (tag fn)
  let item := mkProj ``ProbeHolder 0 (mkApp (mkConst ``ProbeHolder.mk) types)
  let field := fun i term => mkProj ``ProbeTypes i term
  let pair := mkConst ``probePair
  let taggedField := fun label a b =>
    (label, mkForall `x .default (field 0 (tag (mkConst a))) n,
      mkLambda `x .default (field 0 (tag (mkConst b))) z)
  let rebuild := mkApp2 (mkConst ``ProbeTypes.mk) (field 0 pair) (field 1 pair)
  let indexed := fun arg => mkApp (mkConst ``IndexedByPair) arg
  let shared := mkForall `a .default (field 0 item) (field 1 item)
  let pairArrow := fun name result =>
    mkForall `x .default (field 0 (mkConst name)) result
  let comparePair := fun label name result expected =>
    (label, mkForall `f .default (pairArrow name result) n,
      mkLambda `f .default (pairArrow ``concretePair expected) z)
  let second := fun name => field 1 (mkConst name)
  let unitArrow := fun value result =>
    mkForall `x .default (mkApp (mkConst ``UnitIndex) (mkConst value)) (mkConst result)
  let unitCase := fun label a b =>
    (label, mkForall `f .default (unitArrow a ``ProbeUnit) n,
      mkLambda `f .default (unitArrow b ``UnitAlias) z)
  let cases := [
    unitCase "unitForward" ``unitA ``unitB,
    unitCase "unitReverse" ``unitB ``unitA,
    unitCase "unitSame" ``unitA ``unitA,
    unitCase "unitBothAliases" ``unitB ``unitC,
    callFn "letFn" letFn, callFn "betaFn" betaFn,
    callFn "nestedLetFn" (mkLet `T (mkSort .one) letFn x),
    callFn "tagAfterBeta" (mkApp (mkLambda `T .default (mkSort .one) (tag x)) fn),
    ("reuseLetFn", (useFn letFn).1, mkLambda `f .default letFn calls),
    ("reuseBetaFn", (useFn betaFn).1, mkLambda `f .default betaFn calls),
    callBoth "sharedDomain" letFn letFn,
    callBoth "letInnerFirst" letFn wrapped,
    callBoth "letOuterFirst" wrapped letFn,
    callBoth "innerSubst" dependent letFn,
    callBoth "letDomainName" letFn (mkLet `U (mkSort .one) fn x),
    callBoth "letDomainFlag" letFn (mkLet `T (mkSort .one) fn x true),
    callBoth "betaDomainName" betaFn (mkApp (mkLambda `U .default (mkSort .one) x) fn),
    scopedCalls "openLetOuter" openLet false,
    scopedCalls "openLetInner" openLet true,
    scopedCalls "openBetaOuter" openBeta false,
    scopedCalls "openBetaInner" openBeta true,
    callFn "twoArgBeta" (mkApp2 firstType fn n),
    callFn "bareFn" fn, callFn "taggedFn" (tag fn), callFn "doubleTaggedFn" (tag (tag fn)),
    ("lambda", fn, id), ("apply", n, mkApp id z), ("let", n, letx succ x),
    ("simpleCombine", n, mkApp2 (mkConst `combine) z z),
    ("simpleNatAdd", n, mkApp2 (mkConst ``Nat.add) z z),
    ("cacheNestedLet", n, mkLet `x n (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias))
      (mkLet `y n (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0))
        (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0)))),
    ("cacheLetProjection", n, mkLet `p (mkConst ``HeartbeatPair)
      (mkApp2 (mkConst ``HeartbeatPair.mk)
        (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias))
        (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias)))
      (mkLet `x n (mkProj ``HeartbeatPair 0 (mkBVar 0))
        (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkProj ``HeartbeatPair 1 (mkBVar 1))))),
    ("cacheProjectionAlias", n, mkLet `p (mkConst ``HeartbeatPair)
      (mkApp2 (mkConst ``HeartbeatPair.mk) (mkConst `heartbeatAlias)
        (mkApp (mkConst ``Nat.succ) (mkConst `heartbeatAlias)))
      (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0))
        (mkProj ``HeartbeatPair 1 (mkBVar 0)))),
    ("cacheSingleProjection", n, mkLet `p (mkConst ``HeartbeatPair)
      (mkApp2 (mkConst ``HeartbeatPair.mk) (mkConst `heartbeatAlias)
        (mkApp (mkConst ``Nat.succ) (mkConst `heartbeatAlias)))
      (mkProj ``HeartbeatPair 0 (mkBVar 0))),
    ("cacheProjectionSame", n, mkLet `p (mkConst ``HeartbeatPair)
      (mkApp2 (mkConst ``HeartbeatPair.mk) (mkConst `heartbeatAlias)
        (mkApp (mkConst ``Nat.succ) (mkConst `heartbeatAlias)))
      (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0))
        (mkProj ``HeartbeatPair 0 (mkBVar 0)))),
    ("cacheProjectionReuse", n, mkLet `p (mkConst ``HeartbeatPair)
      (mkApp2 (mkConst ``HeartbeatPair.mk) (mkConst `heartbeatAlias)
        (mkApp (mkConst ``Nat.succ) (mkConst `heartbeatAlias)))
      (mkApp2 (mkConst ``Nat.add)
        (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0)) (mkProj ``HeartbeatPair 1 (mkBVar 0)))
        (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0)) (mkProj ``HeartbeatPair 1 (mkBVar 0))))),
    ("cacheBetaProjection", n, mkApp
      (mkLambda `p .default (mkConst ``HeartbeatPair)
        (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0))
          (mkProj ``HeartbeatPair 1 (mkBVar 0))))
      (mkApp2 (mkConst ``HeartbeatPair.mk)
        (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias))
        (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias)))),
    ("cacheReusedProjection", n, mkLet `p (mkConst ``HeartbeatPair)
      (mkApp2 (mkConst ``HeartbeatPair.mk)
        (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias))
        (mkApp2 (mkConst ``Nat.add) (mkConst `heartbeatAlias) (mkConst `heartbeatAlias)))
      (mkApp2 (mkConst ``Nat.add)
        (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0)) (mkProj ``HeartbeatPair 1 (mkBVar 0)))
        (mkApp2 (mkConst ``Nat.add) (mkProj ``HeartbeatPair 0 (mkBVar 0)) (mkProj ``HeartbeatPair 1 (mkBVar 0))))),
    ("shared", n, twice succ), ("nested", n, twice (twice succ)),
    ("letShared", n, letx succ (twice succ)),
    ("body", fn, mkLambda `x .default n (twice (mkApp (mkConst ``Nat.succ) x))),
    ("distinctLocals", n, combinePair (useLocal next) (useLocal (twice next))),
    ("outerReuse", fn, mkLambda `x .default n
      (combinePair next (useLocal (mkApp (mkConst ``Nat.succ) (mkBVar 1))))),
    ("renamed", n, combinePair (useLocal next) (mkApp (mkLambda `y .default n next) z)),
    ("implicitBinder", n, combinePair (useLocal next) (mkApp (mkLambda `x .implicit n next) z)),
    ("renamedLet", n, combinePair (letx succ next) (mkLet `y n succ next)),
    ("nondepLet", n, combinePair (letx succ next) (mkLet `x n succ next true)),
    ("changedLet", n, combinePair (letx succ next) (mkLet `y n z next)),
    ("shadow", n, letx succ (letx succ x)), ("dependent", depType, depId),
    ("borrowed", n, mkApp2 (mkConst ``Nat.add) succ succ),
    ("innerFirst", n, combinePair tagged (tag tagged)),
    ("outerFirst", n, combinePair (tag tagged) tagged),
    ("sameTag", n, twice tagged),
    ("twoDomains", mkForall `a .default n (mkForall `b .default (tag n) n),
      mkLambda `a .default n (mkLambda `b .default (tag n) x)),
    ("taggedType", mkForall `x .default (tag n) n, mkLambda `x .default (tag n) x),
    callFn "recFalse" (chooseType fn n off),
    callFn "recTrue" (chooseType n fn on),
    callFn "recTwice" (chooseType n (chooseType fn n off) on),
    callFn "recTagged" (chooseType n (tag fn) on),
    callFn "natRecZero" (natType z),
    callFn "natRecCtor" (natType (mkConst ``Nat.zero)),
    callFn "natRecOne" (natType (mkRawNatLit 1)),
    callFn "natRecSucc" (natType succ),
    callFn "natRecThree" (natType (mkRawNatLit 3)),
    callFn "kCtor" (mkApp kType (mkConst ``ProbeK.intro)),
    callFn "kProof" (mkApp kType (mkConst ``probeKProof)),
    callFn "boxEta" (mkApp boxType (mkConst ``probeBox)),
    callFn "boxCtor" (mkApp boxType (mkApp (mkConst ``ProbeBox.mk) z)),
    ("kUnused", (useFn (mkApp kType (mkConst ``probeKProof))).1,
      mkLambda `f .default (mkApp kType (mkConst ``probeKProof)) z),
    callFn "projFirst" (field 0 types),
    callBoth "projLet" (field 0 (mkApp2 (mkConst ``ProbeTypes.mk) wrapped fn)) letFn,
    callFn "projTagged" (field 1 types),
    callFn "projNested" (field 0 item),
    ("pairEta", indexed rebuild, mkConst ``pairWitness),
    ("pairAlias", indexed (mkConst ``pairAlias), mkConst ``pairWitness),
    ("fieldAlias", field 0 (mkConst ``pairAlias), mkConst ``firstWitness),
    ("fieldNat", field 0 (mkConst ``concretePair), z),
    taggedField "taggedAlias" ``pairAlias ``probePair,
    taggedField "taggedOther" ``otherPair ``probePair,
    taggedField "taggedMixed" ``namedPair ``mixedPair,
    taggedField "taggedDifferentTail" ``differentTail ``concretePair,
    taggedField "taggedDifferentHead" ``differentHead ``concretePair,
    comparePair "pairRepeat" ``namedPair (second ``namedPair) (second ``concretePair),
    comparePair "pairMixed" ``mixedPair (second ``mixedPair) (second ``concretePair),
    comparePair "fieldThenDirect" ``namedPair (mkConst ``ProbeNat) n,
    ("otherPair", field 0 (mkConst ``otherPair), mkConst ``firstWitness),
    ("otherField", field 1 pair, mkConst ``firstWitness),
    ("unknownFieldType", field 0 pair, z),
    callFn "deltaOne" (mkApp (mkConst ``ProbeFn) z),
    callFn "deltaTwo" (mkApp (mkConst ``ProbeOuter) z),
    callFn "deltaAlias" (mkApp (mkConst ``ProbeAlias) z),
    callFn "deltaConstant" (mkApp (mkConst ``ProbeConstant) z),
    ("compareArrow", mkConst ``ProbeArrow, id),
    ("namedArrow", mkConst ``ProbeNamedArrow, id),
    scopedPair "sameOuter" firstCall (secondCall (mkBVar 1)),
    scopedPair "sameInner" (secondCall (mkBVar 1)) firstCall,
    scopedPair "differentLocal" firstCall (secondCall x),
    ("betaNamedArrow", mkApp (mkLambda `T .default (mkSort .one) x)
      (mkForall `x .default (mkConst ``ProbeNat) (mkConst ``ProbeNat)), id),
    ("etaRight", mkApp (mkConst ``ProbeOn) expanded, mkConst ``plainMap),
    ("etaLeft", mkApp (mkConst ``ProbeOn) plain, mkConst ``expandedMap),
    ("compareAlias", mkApp (mkConst ``ProbeAlias) z, id),
    ("compareConstant", mkApp (mkConst ``ProbeConstant) z, id),
    ("projShared", (useFn shared).1, mkLambda `f .default shared z),
    ("recUnused", (useFn (chooseType n fn on)).1, mkLambda `f .default (chooseType n fn on) z)]
  let definitions := cases.map fun (label, type, value) =>
    (label, Declaration.defnDecl {
      name := `beatProbe, levelParams := [], type, value,
      hints := .opaque, safety := .safe })
  let thm := fun a => Declaration.thmDecl {
    name := `beatProbe, levelParams := [], type := (identity a).1, value := (identity a).2 }
  let opq := Declaration.opaqueDecl {
    name := `beatProbe, levelParams := [], type := (identity (tag n)).1,
    value := (identity (tag n)).2, isUnsafe := false }
  let group := fun safety (names : List Name) => Declaration.mutualDefnDecl (names.map fun name => {
    name, levelParams := [], type := (identity (tag n)).1,
    value := (identity (tag n)).2, hints := .opaque, safety })
  let u := Level.param `u
  let v := Level.param `v
  let levelCases := [("same", Level.max u v), ("flipped", Level.max v u), ("different", u)]
  let levels := levelCases.flatMap fun (label, w) =>
    let probe := fun suffix type name =>
      (label ++ suffix, Declaration.defnDecl {
        name := `beatProbe, levelParams := [`u, `v], type,
        value := mkConst name [Level.max u v], hints := .opaque, safety := .safe })
    [probe "Level" (mkConst ``ProbeLevel [w]) ``levelWitness,
     probe "At" (mkApp (mkConst ``ProbeAt [w]) (mkConst ``Nat.zero)) ``atWitness,
     probe "Literal" (mkApp (mkConst ``ProbeAt [w]) z) ``atWitness,
     probe "Numeral" (mkApp (mkConst ``ProbeAt [w]) z) ``numWitness]
  let eraseLevels := levelCases.map fun (label, w) =>
    let erase := fun f l => mkApp (mkConst f [l]) (mkConst ``ProbeLevel [l])
    let arrow := fun a b => mkForall `x .default a b
    let both := fun a b => arrow (erase ``ProbeErase a) (erase ``ProbeEraseAlias b)
    let uv := Level.max u v
    (label ++ "Erase", Declaration.defnDecl {
      name := `beatProbe, levelParams := [`u, `v], type := arrow (both w uv) n,
      value := mkLambda `f .default (both uv w) z, hints := .opaque, safety := .safe })
  let tree := mkConst `BeatTree
  let induct := fun (type : Expr) (ctors : List Constructor) =>
    Declaration.inductDecl [] 0 [⟨`BeatTree, type, ctors⟩] false
  let bindType := fun body => mkForall `α .default (mkSort .one) body
  let header := bindType (mkSort .one)
  let paramFamily := fun (ctors : List Constructor) =>
    Declaration.inductDecl [] 1 [⟨`BeatTree, header, ctors⟩] false
  let leaf := bindType (mkApp tree (mkBVar 0))
  let box := bindType (mkForall `x .default (mkBVar 0) (mkApp tree (mkBVar 1)))
  let node := bindType (mkForall `x .default (mkApp tree (mkBVar 0)) (mkApp tree (mkBVar 1)))
  let arrow := fun a b => mkForall .anonymous .default a b
  let withField := fun field => induct (mkSort .one) [⟨`BeatTree.mk, arrow field tree⟩]
  let annotated := fun field => mkApp (mkConst ``outParam [.one]) field
  let predicate := fun header ctor => induct header [⟨`BeatTree.mk, ctor⟩]
  let propSort := mkSort .zero
  let indexed := arrow n propSort
  let direct := mkApp tree (mkBVar 0)
  let mapped := mkApp tree (mkApp (mkConst ``probeMap) (mkBVar 0))
  let predicates := [
    ("propHidden", predicate propSort (arrow n tree)),
    ("propHiddenPair", predicate propSort (arrow n (arrow n tree))),
    ("propProof", predicate propSort (arrow (mkConst ``ProbeProp) tree)),
    ("propIndex", predicate indexed (arrow n direct)),
    ("propMapped", predicate indexed (arrow n mapped)),
    ("propOut", predicate propSort (arrow (annotated n) tree))]
  for (label, decl) in predicates do
    let .ok checked := env.addDeclCore 0 100000 decl none | throwError "invalid predicate"
    let some info := checked.find? `BeatTree.rec | throwError "missing recursor"
    IO.println s!"ELIM {label} {info.levelParams.length}"
  let families := predicates ++ [
    ("outField", withField (annotated n)),
    ("outChild", withField (annotated tree)),
    ("outFunction", withField (annotated (arrow n tree))),
    ("functionField", withField (arrow n n)),
    ("functionChild", withField (arrow n tree)),
    ("binaryChild", withField (arrow n (arrow n tree))),
    ("negativeChild", withField (arrow tree n)),
    ("doubleNegative", withField (arrow (arrow tree n) n)),
    ("paramEmpty", paramFamily []),
    ("paramLeaf", paramFamily [⟨`BeatTree.leaf, leaf⟩]),
    ("paramBox", paramFamily [⟨`BeatTree.box, box⟩]),
    ("paramNode", paramFamily [⟨`BeatTree.node, node⟩]),
    ("paramMutual", Declaration.inductDecl [] 1
      [⟨`BeatTree, header, []⟩, ⟨`BeatForest, header, []⟩] false),
    ("indField", induct (mkSort .one) [⟨`BeatTree.mk, mkForall .anonymous .default n tree⟩]),
    ("indRec", induct (mkSort .one) [⟨`BeatTree.mk, mkForall .anonymous .default tree tree⟩]),
    ("indEmpty", induct (mkSort .one) []),
    ("indEmptyProp", induct (mkSort .zero) []),
    ("indEmptyIndex", induct (mkForall `i .default n (mkSort .one)) []),
    ("indUnit", induct (mkSort .one) [⟨`BeatTree.mk, tree⟩]),
    ("indTrue", induct (mkSort .zero) [⟨`BeatTree.mk, tree⟩]),
    ("indBool", induct (mkSort .one) [⟨`BeatTree.a, tree⟩, ⟨`BeatTree.b, tree⟩])]
  for (label, decl) in definitions ++ levels ++ eraseLevels ++ families ++ [
      ("opaqueId", opq), ("proofId", thm p), ("taggedProof", thm (tag p)),
      ("singleUnsafe", group .unsafe [`probeA]),
      ("sharedUnsafe", group .unsafe [`probeA, `probeB]),
      ("sharedPartial", group .partial [`probeA, `probeB, `probeC])] do
    for b in [1:151] do
      let result := (Task.spawn (prio := .dedicated) fun _ =>
        outcome (env.addDeclCore b.toUSize 100000 decl none)).get
      if result != "timeout" then
        IO.println s!"COST {label} {b} {result}"
        break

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
  -- 深い項は先に公理の型として登録し、比較だけに小さな深さ上限を設定する。
  let index := mkConst ``ProbeAt [.one]
  for count in [8:34] do
    let witness := Declaration.axiomDecl
      ⟨⟨`offsetWitness, [], mkApp index (mkDeepNat count)⟩, false⟩
    let .ok checked := env.addDeclCore 0 100000 witness none | throwError "missing witness"
    let decl := Declaration.defnDecl {
      name := `offset, levelParams := [], type := mkApp index (mkRawNatLit count),
      value := mkConst `offsetWitness, hints := .opaque, safety := .safe }
    for depth in [1, 2] do
      IO.println s!"OFFSET {count} {depth} {outcome (checked.addDeclCore 0 depth decl none)}"
  let succ := mkConst ``Nat.succ
  let projected := mkProj ``OffsetFn 0 (mkApp (mkConst ``OffsetFn.mk) succ)
  for useFn in [true, false] do
    let mut term := mkRawNatLit 0
    for _ in [:1024] do
      term := if useFn then mkApp projected term else
        mkProj ``OffsetNat 0 (mkApp (mkConst ``OffsetNat.mk) (mkApp succ term))
    let witness := Declaration.axiomDecl
      ⟨⟨`projectionWitness, [], mkApp index term⟩, false⟩
    let .ok checked := env.addDeclCore 0 100000 witness none | throwError "missing projection witness"
    for target in [1024, 1025] do
      let decl := Declaration.defnDecl {
        name := `offset, levelParams := [], type := mkApp index (mkRawNatLit target),
        value := mkConst `projectionWitness, hints := .opaque, safety := .safe }
      for depth in [12, 128] do
        IO.println s!"PROJECTED {useFn} {target} {depth} {outcome (checked.addDeclCore 0 depth decl none)}"
  -- 左結合の適用列。関数の宣言だけ先に十分な予算で登録する。
  for count in [15, 16, 31, 32, 1024] do
    let mut signature := n
    let mut call := mkConst `manyArgs
    for _ in [:count] do
      signature := mkForall .anonymous .default n signature
      call := mkApp call (mkRawNatLit 0)
    let fn := Declaration.axiomDecl ⟨⟨`manyArgs, [], signature⟩, false⟩
    let .ok checked := env.addDeclCore 0 100000 fn none | throwError "missing manyArgs"
    let decl := Declaration.defnDecl {
      name := `manyResult, levelParams := [], type := n, value := call,
      hints := .opaque, safety := .safe }
    for depth in [1, 2, 128] do
      IO.println s!"LEFT {count} {depth} {outcome (checked.addDeclCore 0 depth decl none)}"
  let tag := fun e => Expr.mdata ⟨[ (`flag, .ofBool true) ]⟩ e
  for count in [7, 8, 15, 16, 1024] do
    let mut term := mkRawNatLit 0
    for _ in [:count] do
      term := mkApp (mkConst ``Nat.succ) (tag term)
    let decl := Declaration.defnDecl {
      name := `taggedNat, levelParams := [], type := n, value := term,
      hints := .opaque, safety := .safe }
    for depth in [1, 2, 256] do
      IO.println s!"TAGGED {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
  for count in [6, 7, 8, 14, 15, 16, 1024] do
    let mut term := mkRawNatLit 0
    for _ in [:count] do
      term := mkLet `x n (mkRawNatLit 1) (mkApp2 (mkConst ``Nat.add) (mkBVar 0) term)
    let decl := Declaration.defnDecl {
      name := `letSum, levelParams := [], type := n, value := term,
      hints := .opaque, safety := .safe }
    for depth in [1, 2, 256] do
      IO.println s!"LETSUM {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
  for count in [7, 8, 15, 16, 31, 32, 1024] do
    let mut domain := n
    let mut codomain := n
    for _ in [:count] do
      domain := mkForall .anonymous .default domain n
      codomain := mkForall .anonymous .default n (tag codomain)
    for (label, ty) in [("domain", domain), ("body", codomain)] do
      let decl := Declaration.axiomDecl ⟨⟨`deepPi, [], ty⟩, false⟩
      for depth in [1, 2, 256] do
        IO.println s!"PI {label} {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
  for (label, wrap) in [("APPEQ", id), ("TAGAPP", tag)] do
    for count in [8, 12, 14, 16, 30, 512, 1024] do
      let mut lhs := mkRawNatLit 0
      let mut rhs := mkConst ``Nat.zero
      for _ in [:count] do
        lhs := mkApp (mkConst ``probeMap) (wrap lhs)
        rhs := mkApp (mkConst ``probeMap) (wrap rhs)
      let atType := mkApp (mkConst ``ProbeAt [.zero])
      let decl := Declaration.defnDecl {
        name := `appEq, levelParams := [], type := mkForall `x .default (atType lhs) n,
        value := mkLambda `x .default (atType rhs) (mkRawNatLit 0),
        hints := .opaque, safety := .safe }
      for depth in [1, 2, 256] do
        IO.println s!"{label} {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
  for count in [6, 7, 8, 14, 15, 16, 1024] do
    for label in ["domain", "body"] do
      let wrap := fun t => if label == "domain" then mkForall .anonymous .default (tag t) n
                           else mkForall .anonymous .default n (tag t)
      let mut lhs := n
      let mut rhs := mkConst ``ProbeNat
      for _ in [:count] do
        lhs := wrap lhs
        rhs := wrap rhs
      let decl := Declaration.defnDecl {
        name := `taggedEq, levelParams := [], type := mkForall `x .default lhs n,
        value := mkLambda `x .default rhs (mkRawNatLit 0),
        hints := .opaque, safety := .safe }
      for depth in [1, 2, 256] do
        IO.println s!"TAGEQ {label} {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
  for count in [14, 15, 16, 30, 31, 32, 1024] do
    let mut lhs := n
    let mut rhs := mkConst ``ProbeNat
    for _ in [:count] do
      lhs := mkForall .anonymous .default lhs n
      rhs := mkForall .anonymous .default rhs n
    let decl := Declaration.defnDecl {
      name := `domainEq, levelParams := [], type := mkForall `x .default lhs n,
      value := mkLambda `x .default rhs (mkRawNatLit 0),
      hints := .opaque, safety := .safe }
    for depth in [1, 2, 256] do
      IO.println s!"DOMEQ {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
  for count in [14, 15, 16, 30, 31, 32, 1024] do
    let mut value := mkRawNatLit 0
    let mut type := n
    for _ in [:count] do
      value := mkLet `x n value (mkBVar 0)
      type := mkLet `x type (mkRawNatLit 0) n
    for (label, ty, body) in [("value", n, value), ("type", mkSort .one, type)] do
      let decl := Declaration.defnDecl {
        name := `letNested, levelParams := [], type := ty, value := body,
        hints := .opaque, safety := .safe }
      for depth in [1, 2, 256] do
        IO.println s!"LETNEST {label} {count} {depth} {outcome (env.addDeclCore 0 depth decl none)}"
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
