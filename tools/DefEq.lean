import Lean.CoreM
open Lean

structure Token (α : Type) where
axiom token : (α : Type) → Token α
structure Wrapped where
  val : Unit
axiom wrap : Unit → Wrapped
structure Counted where
  val : Nat
axiom count : Nat → Counted
structure Dep where
  α : Type
  val : α
axiom dep : (α : Type) → α → Dep
structure OneField where
  val : Nat
axiom oneField : OneField
axiom unitA : Unit
axiom unitB : Unit
axiom etaFn : Nat → Nat
def etaId (x : Nat) : Nat := x
axiom ProofP : Prop
axiom ProofQ : Prop
axiom proofA : ProofP
axiom proofB : ProofP
axiom proofOther : ProofQ
def ProofAlias : Prop := ProofP
axiom proofAlias : ProofAlias

inductive AtZero : Nat → Prop where
  | intro : AtZero 0
axiom zeroProof : AtZero 0
axiom oneProof : AtZero 1

inductive ParamZero (a : Nat) : Nat → Prop where
  | intro : ParamZero a 0

inductive ProofBox : Prop where
  | mk : True → ProofBox
axiom boxed : ProofBox

inductive ProjectionLoop : Type where
  | mk : ProjectionLoop → ProjectionLoop
axiom loopValue : ProjectionLoop

private def annotate (flag : Bool) (term : Expr) : Expr := Id.run do
  let mut e := term
  for _ in [:2048] do
    e := .mdata ⟨[(`flag, .ofBool flag)]⟩ e
  return e

#eval show CoreM Unit from do
  let env ← getEnv
  let x := annotate true (mkRawNatLit 7)
  let same := annotate false (mkRawNatLit 7)
  let other := annotate false (mkRawNatLit 8)
  let check := (Kernel.check env {} x).toOption == some (mkConst ``Nat)
  let reduce := (Kernel.whnf env {} x).toOption == some (mkRawNatLit 7)
  for (label, y) in [("same", same), ("other", other), ("bare", mkRawNatLit 7)] do
    let eq ← ofExceptKernelException (Kernel.isDefEq env {} x y)
    IO.println s!"META {label} {check} {reduce} {eq}"

#eval show CoreM Unit from do
  let env ← getEnv
  let mut term := mkConst ``loopValue
  for _ in [:2048] do term := mkProj ``ProjectionLoop 0 term
  let check := (Kernel.check env {} term).toOption == some (mkConst ``ProjectionLoop)
  let stuck := (Kernel.whnf env {} term).toOption == some term
  IO.println s!"PROJ deep {check} {stuck}"

#eval show CoreM Unit from do
  let env ← getEnv
  let n := mkConst ``Nat
  let motive := mkLambda `i .default n
    (mkLambda `h .default (mkApp (mkConst ``AtZero) (mkBVar 0)) n)
  let recFn := mkApp2 (mkConst ``AtZero.rec [.one]) motive (mkRawNatLit 9)
  for (label, index, proof) in [("zero", 0, ``zeroProof), ("one", 1, ``oneProof),
      ("wrongIndex", 1, ``zeroProof), ("wrongProof", 0, ``oneProof),
      ("missing", 0, `AbsentProof)] do
    let term := mkApp2 recFn (mkRawNatLit index) (mkConst proof)
    let result := match Kernel.whnf env {} term with
      | .ok value => if value == mkRawNatLit 9 then "nine" else if value == term then "stuck" else "other"
      | .error _ => "error"
    IO.println s!"MAJOR {label} {result}"
  let hole := mkMVar ⟨`hole⟩
  let zero := mkRawNatLit 0
  let erase := mkLambda `x .default n zero
  let hidden := mkApp erase hole
  let levelHole := mkApp (mkLambda `a .default (mkSort (.mvar ⟨`u⟩)) zero) n
  let id : FVarId := ⟨`localProof⟩
  for (label, index, supplied) in [("plain", zero, zero), ("hole", hole, zero),
      ("erased", hidden, zero), ("tagged", Expr.mdata {} hidden, zero),
      ("let", mkLet `x n hole zero, zero), ("closed", mkApp erase zero, zero),
      ("universe", levelHole, zero), ("argument", zero, hole)] do
    let ctx := ({} : LocalContext).mkLocalDecl id `h (mkApp (mkConst ``AtZero) index)
    let call := mkApp2 recFn supplied (mkFVar id)
    let result := match Kernel.whnf env ctx call with
      | .ok value => if value == mkRawNatLit 9 then "nine" else if value == call then "stuck" else "other"
      | .error _ => "error"
    IO.println s!"MAJOR index.{label} {result}"
  let family := mkApp (mkConst ``ParamZero) hole
  let ctx := ({} : LocalContext).mkLocalDecl id `h (mkApp family zero)
  let paramMotive := mkLambda `i .default n (mkLambda `h .default (mkApp family (mkBVar 0)) n)
  let call := mkApp5 (mkConst ``ParamZero.rec [.one]) hole paramMotive (mkRawNatLit 9) zero (mkFVar id)
  IO.println s!"MAJOR parameter {(Kernel.whnf env ctx call).toOption == some (mkRawNatLit 9)}"
  let boxMotive := mkLambda `b .default (mkConst ``ProofBox) n
  let branch := mkLambda `h .default (mkConst ``True) (mkRawNatLit 9)
  let term := mkApp3 (mkConst ``ProofBox.rec [.one]) boxMotive branch (mkConst ``boxed)
  IO.println s!"MAJOR box {(Kernel.whnf env {} term).toOption == some (mkRawNatLit 9)}"
  let z := mkRawNatLit 0
  let nine := mkRawNatLit 9
  let step := mkLambda `x .default n (mkLambda `r .default n (mkBVar 0))
  for us in [[], [Level.one], [.one, .zero]] do
    let cases := [("nat", mkApp4 (mkConst ``Nat.rec us) (mkLambda `x .default n n) nine step z),
                  ("k", mkApp4 (mkConst ``AtZero.rec us) motive nine z (mkConst ``zeroProof)),
                  ("eta", mkApp3 (mkConst ``ProofBox.rec us) boxMotive branch (mkConst ``boxed)),
                  ("ctor", mkApp3 (mkConst ``ProofBox.rec us) boxMotive branch
                    (mkApp (mkConst ``ProofBox.mk) (mkConst ``True.intro)))]
    for (label, e) in cases do
      let answer := match Kernel.whnf env {} e with
        | .ok v => if v == nine then "nine" else if v == e then "stuck" else "other"
        | .error _ => "error"
      IO.println s!"MAJOR levels {label} {us.length} {(Kernel.check env {} e).isOk} {answer}"

-- バイト列が Lean の文字列になる境界を、カーネルの比較とは分けて検査する。
#eval show IO Unit from do
  let cases : List (String × Array UInt8) := [
    ("empty", #[]), ("embedded", #[65, 0, 240, 159, 141, 181]), ("badLead", #[255]),
    ("overlong", #[192, 128]), ("surrogate", #[237, 160, 128]),
    ("truncated", #[240, 159]), ("max", #[244, 143, 191, 191]),
    ("aboveMax", #[244, 144, 128, 128])]
  for (label, bytes) in cases do
    let result := (String.fromUTF8? ⟨bytes⟩).map fun s => s.toList.map Char.toNat
    IO.println s!"UTF8INPUT {label} {result.isSome} {result.getD []}"

private def compare (env : Environment) (label : String) (a b : Expr) : IO Unit := do
  let result := match Kernel.isDefEq env {} a b with
    | .ok v => toString v
    | .error _ => "error"
  IO.println s!"DEFEQ {label} {result} {Kernel.isDefEqGuarded env {} a b}"

#eval show CoreM Unit from do
  let base ← mkEmptyEnvironment
  let full ← getEnv
  for (label, env) in [("bare", base), ("full", full)] do
    let x := mkConst `Absent
    let u := Level.param `u
    let id := mkConst ``eagerReduce [u]
    let identity := mkLambda `α .implicit (mkSort u) (mkLambda `x .default (mkBVar 0) (mkBVar 0))
    let zero := mkRawNatLit 0
    let yes := mkConst ``Bool.true
    let extra := mkConst ``Bool.true [.zero]
    let sameNat := mkApp2 (mkConst ``Nat.beq) zero zero
    for (kind, a, b) in [("same", x, x), ("unknown", x, zero), ("reverse", zero, x),
        ("boolLeft", extra, yes), ("boolRight", yes, extra),
        ("boolReduce", sameNat, extra), ("boolReverse", extra, sameNat),
        ("boolFalse", mkConst ``Bool.false [.zero], mkConst ``Bool.false),
        ("natural", zero, mkRawNatLit 1), ("strings", mkStrLit "a", mkStrLit "b"),
        ("mixed", mkStrLit "a", zero), ("level", id, identity), ("constructor", zero, mkConst ``Nat.zero)] do
      compare env s!"{label}.{kind}" a b
  for (ctor, fn) in [(``Token.mk, ``token), (``Wrapped.mk, ``wrap), (``Counted.mk, ``count), (``Dep.mk, ``dep)] do
    compare full s!"{ctor}" (mkConst ctor) (mkConst fn)
    compare full s!"{ctor}.reverse" (mkConst fn) (mkConst ctor)
  for ty in [``Unit, ``Nat] do
    compare full s!"Dep.{ty}" (mkApp (mkConst ``Dep.mk) (mkConst ty)) (mkApp (mkConst ``dep) (mkConst ty))
  let one := mkConst ``oneField
  let etaRecord := mkApp (mkConst ``OneField.mk) (mkProj ``OneField 0 one)
  compare full "record.eta" one etaRecord
  compare full "record.eta.reverse" etaRecord one
  compare full "record.mismatch" one (mkApp (mkConst ``OneField.mk) (mkRawNatLit 0))
  compare full "unit.values" (mkConst ``unitA) (mkConst ``unitB)
  compare full "proof.irrel" (mkConst ``proofA) (mkConst ``proofB)
  compare full "proof.alias" (mkConst ``proofA) (mkConst ``proofAlias)
  compare full "proof.differentType" (mkConst ``proofA) (mkConst ``proofOther)
  let f := mkConst ``etaFn
  let x := mkBVar 0
  compare full "function.eta" f (mkLambda `x .default (mkConst ``Nat) (mkApp f x))
  let wrapped := mkLambda `x .default (mkConst ``Nat) (mkApp (mkConst ``etaId) (mkApp f x))
  compare full "function.eta.afterBeta" f wrapped
  compare full "function.eta.mismatch" f (mkLambda `x .default (mkConst ``Nat) (mkApp f (mkApp (mkConst ``Nat.succ) x)))

  -- 検査用の分岐で本体だけを隠し、構造体の η 規則を使えなくする。
  let info ← getConstInfo ``String.ofList
  let decl := Declaration.axiomDecl ⟨info.toConstantVal, false⟩
  let .ok hidden := full.addDeclCore 0 1000 decl none false | throwError "hide String.ofList"
  let nil := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Char)
  let item := mkApp (mkConst ``Char.ofNat) (mkRawNatLit 33590)
  let chars := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Char) item nil
  let explicit := mkApp (mkConst ``String.ofList) chars
  let .ok head := Kernel.whnf hidden {} explicit | throwError "whnf"
  unless head == explicit do throwError "unexpected unfolding"
  compare hidden "string.forward" (mkStrLit "茶") explicit
  compare hidden "string.reverse" explicit (mkStrLit "茶")
  compare hidden "string.different" (mkStrLit "a") explicit
  compare hidden "string.empty" (mkStrLit "") (mkApp (mkConst ``String.ofList) nil)
  let other := Declaration.axiomDecl ⟨⟨`otherString, [], info.type⟩, false⟩
  let .ok extended := hidden.addDeclCore 0 1000 other none | throwError "otherString"
  compare extended "string.other" (mkStrLit "茶") (mkApp (mkConst `otherString) chars)
  let text := String.ofList ['A', Char.ofNat 0, '🍵']
  for (label, codes) in [("nul", [65, 0, 127861]), ("prefix", [65]), ("skip", [65, 127861])] do
    let values := codes.foldr (fun n rest =>
      mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Char)
        (mkApp (mkConst ``Char.ofNat) (mkRawNatLit n)) rest) nil
    compare hidden s!"string.{label}" (mkStrLit text) (mkApp (mkConst ``String.ofList) values)
  let prop := mkSort .zero
  let mut body := mkBVar 2048
  let mut expected := mkConst ``True
  for _ in [:2048] do
    body := mkLambda `x .default prop body
    expected := mkLambda `x .default prop expected
  let applied := mkApp (mkLambda `p .default prop body) (mkConst ``True)
  compare extended "beta.deep" applied expected
  let mut lets := mkRawNatLit 0
  for _ in [:2048] do
    lets := mkLet `x (mkConst ``Nat) (mkRawNatLit 1) lets
  compare extended "let.deep" lets (mkRawNatLit 0)
