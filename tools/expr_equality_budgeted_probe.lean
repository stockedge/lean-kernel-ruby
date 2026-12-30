import Lean
open Lean

def emit (label : String) (a b : Expr) (budget : USize) : IO Unit := do
  IO.println s!"EXPREQ_BUDGET {label} {← Expr.eqvBudgeted a b budget}"

def emitStrict (label : String) (a b : Expr) (budget : USize) : IO Unit := do
  IO.println s!"EXPREQ_BUDGET {label} {← Expr.equalBudgeted a b budget}"

def lam (name : String) : Expr :=
  Expr.lam (Name.mkSimple name) (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default

def shared (name : String) : Expr := Id.run do
  let child := lam name
  return Expr.app (Expr.app (Expr.const `f []) child) child

def unshared (leftName rightName : String) : Expr :=
  Expr.app (Expr.app (Expr.const `f []) (lam leftName)) (lam rightName)

def withMetadata (value : DataValue) : Expr :=
  Expr.mdata (KVMap.empty.insert `key value) (Expr.sort Level.zero)

def deepApps (depth : Nat) (baseName : String) : Expr := Id.run do
  let mut term := Expr.const (Name.str .anonymous baseName) []
  for _ in [0:depth] do
    term := Expr.app term (Expr.sort Level.zero)
  return term

def sharedDag (depth : Nat) (baseName : String) : Expr := Id.run do
  let mut term := Expr.const (Name.str .anonymous baseName) []
  for _ in [0:depth] do
    term := Expr.app term term
  return term

def main : IO Unit := do
  -- Separate runtime input allocations exercise string identity fast paths.
  let stdin ← IO.getStdin
  let leftInput ← stdin.getLine
  let rightInput ← stdin.getLine
  let leftString := (leftInput.dropEnd 1).toString
  let rightString := (rightInput.dropEnd 1).toString
  let sharedLeft := shared "x"
  let sharedRight := shared "p"
  let unsharedLeft := unshared "x" "y"
  let unsharedRight := unshared "p" "q"
  emit "shared-3" sharedLeft sharedRight 3
  emit "unshared-3" unsharedLeft unsharedRight 3
  emit "unshared-4" unsharedLeft unsharedRight 4
  emitStrict "deep-app-0" (deepApps 512 leftString) (deepApps 512 rightString) 0
  emitStrict "deep-app-512" (deepApps 512 leftString) (deepApps 512 rightString) 512
  emitStrict "deep-app-513" (deepApps 512 leftString) (deepApps 512 rightString) 513
  emitStrict "shared-dag-12-0" (sharedDag 12 leftString) (sharedDag 12 rightString) 0
  emitStrict "shared-dag-12-78" (sharedDag 12 leftString) (sharedDag 12 rightString) 78
  emitStrict "shared-dag-12-79" (sharedDag 12 leftString) (sharedDag 12 rightString) 79
  emitStrict "binder-name-0"
    (Expr.lam `x (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default)
    (Expr.lam `y (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) 0
  emitStrict "binder-name-1"
    (Expr.lam `x (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default)
    (Expr.lam `y (Expr.sort Level.zero) (Expr.bvar 0) BinderInfo.default) 1
  emitStrict "string-literal-1"
    (Expr.lit (Literal.strVal leftString))
    (Expr.lit (Literal.strVal rightString)) 1
  emitStrict "string-literal-2"
    (Expr.lit (Literal.strVal leftString))
    (Expr.lit (Literal.strVal rightString)) 2
  emitStrict "string-literal-different-0"
    (Expr.lit (Literal.strVal leftString))
    (Expr.lit (Literal.strVal (String.ofList ['ø']))) 0
  emitStrict "metadata-string-3" (withMetadata (.ofString leftString))
    (withMetadata (.ofString rightString)) 3
  emitStrict "metadata-string-4" (withMetadata (.ofString leftString))
    (withMetadata (.ofString rightString)) 4
  emitStrict "metadata-nat-2" (withMetadata (.ofNat (2^80)))
    (withMetadata (.ofNat (2^80))) 2
  emitStrict "metadata-bool-2" (withMetadata (.ofBool true)) (withMetadata (.ofBool true)) 2
  emitStrict "metadata-name-2" (withMetadata (.ofName (Name.str .anonymous "tag")))
    (withMetadata (.ofName (Name.str .anonymous "tag"))) 2
  emitStrict "metadata-int-2" (withMetadata (.ofInt (- (2^80))))
    (withMetadata (.ofInt (- (2^80)))) 2
  emitStrict "metadata-syntax-atom-13"
    (withMetadata (.ofSyntax (.atom .none leftString)))
    (withMetadata (.ofSyntax (.atom .none rightString))) 13
  emitStrict "metadata-syntax-atom-14"
    (withMetadata (.ofSyntax (.atom .none leftString)))
    (withMetadata (.ofSyntax (.atom .none rightString))) 14
  emitStrict "metadata-syntax-missing-2"
    (withMetadata (.ofSyntax .missing)) (withMetadata (.ofSyntax .missing)) 2
  emitStrict "metadata-syntax-synthetic-17"
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨4⟩ true) leftString)))
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨4⟩ true) rightString))) 17
  emitStrict "metadata-syntax-synthetic-18"
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨4⟩ true) leftString)))
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨4⟩ true) rightString))) 18
  emitStrict "metadata-syntax-info-diff-15"
    (withMetadata (.ofSyntax (.atom .none leftString)))
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨4⟩ true) rightString))) 15
  emitStrict "metadata-syntax-info-diff-16"
    (withMetadata (.ofSyntax (.atom .none leftString)))
    (withMetadata (.ofSyntax (.atom (.synthetic ⟨1⟩ ⟨4⟩ true) rightString))) 16
  let syntaxNode : String → Syntax := fun value =>
    .node (.synthetic ⟨1⟩ ⟨4⟩ true) (Name.str .anonymous "kind") #[.atom .none value]
  let syntaxNodeNoInfo : String → Syntax := fun value =>
    .node .none (Name.str .anonymous "kind") #[.atom .none value]
  let syntaxLargePos : String → Syntax := fun value =>
    .atom (.synthetic ⟨2^80⟩ ⟨2^80⟩ true) value
  let syntaxIdent : SourceInfo → String → Syntax := fun info value =>
    .ident info ⟨value, {}, value.rawEndPos⟩ (Name.str .anonymous "x")
      [.namespace (Name.str .anonymous "ns"), .decl (Name.str .anonymous "C") ["field"]]
  let syntaxOriginal : String → String → Syntax := fun leading trailing =>
    .atom (.original ⟨leading, {}, leading.rawEndPos⟩ ⟨0⟩ ⟨trailing, {}, trailing.rawEndPos⟩ ⟨2⟩) leftString
  emitStrict "metadata-syntax-node-39" (withMetadata (.ofSyntax (syntaxNode leftString)))
    (withMetadata (.ofSyntax (syntaxNode rightString))) 39
  emitStrict "metadata-syntax-node-40" (withMetadata (.ofSyntax (syntaxNode leftString)))
    (withMetadata (.ofSyntax (syntaxNode rightString))) 40
  emitStrict "metadata-syntax-node-info-diff-37" (withMetadata (.ofSyntax (syntaxNodeNoInfo leftString)))
    (withMetadata (.ofSyntax (syntaxNode rightString))) 37
  emitStrict "metadata-syntax-node-info-diff-38" (withMetadata (.ofSyntax (syntaxNodeNoInfo leftString)))
    (withMetadata (.ofSyntax (syntaxNode rightString))) 38
  emitStrict "metadata-syntax-node-info-diff-38" (withMetadata (.ofSyntax (syntaxNodeNoInfo leftString)))
    (withMetadata (.ofSyntax (syntaxNode rightString))) 38
  emitStrict "metadata-syntax-large-pos-81" (withMetadata (.ofSyntax (syntaxLargePos leftString)))
    (withMetadata (.ofSyntax (syntaxLargePos rightString))) 81
  emitStrict "metadata-syntax-large-pos-82" (withMetadata (.ofSyntax (syntaxLargePos leftString)))
    (withMetadata (.ofSyntax (syntaxLargePos rightString))) 82
  emitStrict "metadata-syntax-large-pos-info-diff-47"
    (withMetadata (.ofSyntax (.atom .none leftString)))
    (withMetadata (.ofSyntax (syntaxLargePos rightString))) 47
  emitStrict "metadata-syntax-large-pos-info-diff-48"
    (withMetadata (.ofSyntax (.atom .none leftString)))
    (withMetadata (.ofSyntax (syntaxLargePos rightString))) 48
  emitStrict "metadata-syntax-ident-79"
    (withMetadata (.ofSyntax (syntaxIdent .none leftString)))
    (withMetadata (.ofSyntax (syntaxIdent (.synthetic ⟨1⟩ ⟨3⟩ true) rightString))) 79
  emitStrict "metadata-syntax-ident-82"
    (withMetadata (.ofSyntax (syntaxIdent .none leftString)))
    (withMetadata (.ofSyntax (syntaxIdent (.synthetic ⟨1⟩ ⟨3⟩ true) rightString))) 82
  emitStrict "metadata-syntax-ident-80"
    (withMetadata (.ofSyntax (syntaxIdent .none leftString)))
    (withMetadata (.ofSyntax (syntaxIdent (.synthetic ⟨1⟩ ⟨3⟩ true) rightString))) 80
  emitStrict "metadata-syntax-ident-84"
    (withMetadata (.ofSyntax (syntaxIdent .none leftString)))
    (withMetadata (.ofSyntax (syntaxIdent (.synthetic ⟨1⟩ ⟨3⟩ true) rightString))) 84
  emitStrict "metadata-syntax-original-45"
    (withMetadata (.ofSyntax (syntaxOriginal leftString rightString)))
    (withMetadata (.ofSyntax (syntaxOriginal rightString leftString))) 45
  emitStrict "metadata-syntax-original-46"
    (withMetadata (.ofSyntax (syntaxOriginal leftString rightString)))
    (withMetadata (.ofSyntax (syntaxOriginal rightString leftString))) 46
  emit "nested-hash-mismatch-0"
    (Expr.app (Expr.const `f []) (Expr.const `A []))
    (Expr.app (Expr.const `f []) (Expr.const `B [])) 0
  emit "universe-hash-mismatch-0"
    (Expr.const `C [Level.param `u])
    (Expr.const `C [Level.param `v]) 0
