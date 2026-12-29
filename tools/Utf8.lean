import Lean.CoreM
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for text in ["", "a", "茶🍵"] do
    let char := mkConst ``Char
    let mut chars := mkApp (mkConst ``List.nil [.zero]) char
    for c in text.toList.reverse do
      let item := mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.toNat)
      chars := mkApp3 (mkConst ``List.cons [.zero]) char item chars
    let bytes := mkApp (mkConst ``List.utf8Encode) chars
    let refl := mkApp2 (mkConst ``rfl [.one]) (mkConst ``ByteArray) bytes
    let expected := mkApp3 (mkConst ``ByteArray.IsValidUTF8.intro) bytes chars refl
    let field := mkProj ``String 1 (mkStrLit text)
    let proof ← ofExceptKernelException (Kernel.whnf env {} field)
    IO.println s!"VALID {text.length} {proof == expected}"
    let explicit := mkApp (mkConst ``String.ofList) chars
    let other ← ofExceptKernelException (Kernel.whnf env {} (mkProj ``String 1 explicit))
    let same := Kernel.isDefEqGuarded env {} (mkStrLit text) explicit
    IO.println s!"EXPLICIT {text.length} {other == proof} {same}"

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let field := mkProj ``String 0 (mkStrLit "a")
  match Kernel.whnf env {} field with
  | .error (.unknownConstant _ name) => IO.println s!"BARESTR {name}"
  | .error _ => IO.println "BARESTR error"
  | .ok v => IO.println s!"BARESTR {v == field}"

-- xs は中身の分からないリスト。先頭にだけ既知の文字を置く。
#eval show CoreM Unit from do
  let env ← getEnv
  let char := mkConst ``Char
  let list := mkConst ``List [.zero]
  let id : FVarId := ⟨`xs⟩
  let ctx := ({} : LocalContext).mkLocalDecl id `xs (mkApp list char)
  let xs := mkFVar id
  let cons := mkConst ``List.cons [.zero]
  let encode := fun chars => mkApp (mkConst ``List.utf8Encode) chars
  let data := fun bytes => mkProj ``Array 0 (mkProj ``ByteArray 0 bytes)
  for n in [0, 127, 128, 2047, 2048, 55295, 55296, 57343, 57344, 65535, 65536, 127861,
            1114111, 1114112, 4294967361] do
    let c := mkApp (mkConst ``Char.ofNat) (mkRawNatLit n)
    let chars := mkApp3 cons char c xs
    let s := mkApp (mkConst ``String.ofList) chars
    let record ← ofExceptKernelException (Kernel.whnf env ctx s)
    let mut tail := data (mkProj ``String 0 s)
    let mut codes := #[]
    for _ in [:4] do
      let head ← ofExceptKernelException (Kernel.whnf env ctx tail)
      unless head.isAppOfArity ``List.cons 3 do break
      let code := mkApp (mkConst ``UInt8.toNat) head.getAppArgs[1]!
      let value ← ofExceptKernelException (Kernel.whnf env ctx code)
      let some k := value.rawNatLit? | throwError "not a byte"
      codes := codes.push k
      tail := head.appArg!
    let same ← ofExceptKernelException (Kernel.isDefEq env ctx tail (data (encode xs)))
    IO.println s!"UTF8 {n} {record.isAppOfArity ``String.ofByteArray 2} {same} {toJson codes |>.compress}"
