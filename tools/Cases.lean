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
