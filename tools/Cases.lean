-- 入力を変えても結果が変わらない関数を、商の上へ持ち上げる。
def liftZero (r : Nat → Nat → Prop) (q : Quot r) : Nat :=
  Quot.lift (fun _ : Nat ↦ 0) (fun _ _ _ ↦ rfl) q

theorem liftZero_mk (r : Nat → Nat → Prop) (a : Nat) :
    liftZero r (Quot.mk r a) = 0 := rfl

theorem quotientCases (r : Nat → Nat → Prop) (q : Quot r) :
    liftZero r q = 0 :=
  @Quot.ind Nat r (fun z ↦ liftZero r z = 0) (fun _ ↦ rfl) q

def projectValue (p : Nat → Prop) (x : Subtype p) : Nat := x.val

theorem project_mk (p : Nat → Prop) (n : Nat) (h : p n) :
    projectValue p ⟨n, h⟩ = n := rfl

def greeting : String := "こんにちは"

theorem subtypeEta (p : Nat → Prop) (x : Subtype p) :
    Subtype.mk x.val x.property = x := rfl
-- η 等価な関数を添字に持つ等式の除去
theorem etaIndexK (f : Nat → Nat) (h : f = (fun x ↦ f x)) :
    Eq.rec (motive := fun _ _ ↦ Nat) 7 h = 7 := rfl

theorem utf8Bytes : "あ🍵".toByteArray.data.toList =
    [UInt8.ofNat 227, UInt8.ofNat 129, UInt8.ofNat 130, UInt8.ofNat 240,
     UInt8.ofNat 159, UInt8.ofNat 141, UInt8.ofNat 181] := rfl

theorem byteWrap : (UInt8.ofNat 259).toBitVec.toFin.val = 3 := rfl
theorem scalarTea : (Char.ofNat 127861).val.toBitVec.toFin.val = 127861 := rfl
theorem scalarOverflow : (Char.ofNat 4294967361).toNat = 0 := rfl
theorem scalarSurrogate : (Char.ofNat 55296).toNat = 0 := rfl

def Child (T : Type) := Nat → T
def Ignore (_T : Type) := Nat
inductive Arbor where
  | leaf
  | node (children : Child Arbor)
  | label (n : Ignore Arbor)

theorem arborCompute :
    Arbor.rec (motive := fun _ ↦ Nat) 0 (fun _ ih ↦ ih 5) (fun n ↦ n)
      (Arbor.node (fun i ↦ Arbor.label i)) = 5 := rfl

inductive Row (A : Type) : Nat → Type where
  | nil : Row A 0
  | cons (n : Nat) : A → Row A n → Row A n.succ
inductive Forest where
  | leaf
  | node (n : Nat) (xs : Row Forest n)

theorem forestCount :
    Forest.rec (motive_1 := fun _ ↦ Nat) (motive_2 := fun _ _ ↦ Nat)
      1 (fun _ _ ih ↦ ih) 0 (fun _ _ _ a b ↦ Nat.add a b)
      (.node 1 (.cons 0 .leaf .nil)) = 1 := rfl

theorem rowCount :
    Forest.rec_1 (motive_1 := fun _ ↦ Nat) (motive_2 := fun _ _ ↦ Nat)
      1 (fun _ _ ih ↦ ih) 0 (fun _ _ _ a b ↦ Nat.add a b)
      (.cons 1 .leaf (.cons 0 .leaf .nil)) = 2 := rfl

mutual
inductive EvenBag (A : Type) where
  | nil
  | push : A → OddBag A → EvenBag A
inductive OddBag (A : Type) where
  | push : A → EvenBag A → OddBag A
end
inductive Grove where
  | tip
  | fork : OddBag Grove → Grove

theorem groveCount :
    Grove.rec (motive_1 := fun _ ↦ Nat) (motive_2 := fun _ ↦ Nat) (motive_3 := fun _ ↦ Nat)
      1 (fun _ ih ↦ ih) 0 (fun _ _ a b ↦ Nat.add a b) (fun _ _ a b ↦ Nat.add a b)
      (.fork (.push .tip (.push .tip (.push .tip .nil)))) = 3 := rfl

mutual
inductive ExprTree where
  | atom
  | wrap : BlockTree → ExprTree
inductive BlockTree where
  | seq : List ExprTree → BlockTree
end

theorem treeCount :
    ExprTree.rec (motive_1 := fun _ ↦ Nat) (motive_2 := fun _ ↦ Nat) (motive_3 := fun _ ↦ Nat)
      1 (fun _ ih ↦ ih) (fun _ ih ↦ ih) 0 (fun _ _ a b ↦ Nat.add a b)
      (.wrap (.seq [.atom, .wrap (.seq [.atom])])) = 2 := rfl

theorem offsetLarge (n : Nat) : n + 100000 = (n + 99999).succ := rfl
theorem offsetOpen (n m : Nat) : n + m.succ = (n + m).succ := rfl
theorem offsetShift (n : Nat) : (n + 4) + 3 = n + 7 := rfl

def largePower (n : Nat) : Nat := Nat.pow 2 n
abbrev largeAlias (n : Nat) : Nat := largePower n
def discardArg (_n : Nat) : Nat := 7

theorem largeSame : largeAlias (10000000 + 0) = largePower 10000000 := rfl
theorem discarded : discardArg 2 = discardArg 3 := rfl
