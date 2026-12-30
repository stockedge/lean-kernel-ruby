import Lean.CoreM
open Lean

axiom unknownText : String
axiom unknownChar : Char

#eval show CoreM Unit from do
  let env ← getEnv
  let term := mkApp (mkConst ``String.utf8EncodeChar) (mkConst ``unknownChar)
  let head ← ofExceptKernelException (Kernel.whnf env {} term)
  let _ ← ofExceptKernelException (Kernel.check env {} head)
  -- UTF8_TREE
  let args := head.getAppArgs
  let names := [head, args[0]!.bindingBody!.bindingDomain!, args[1]!.bindingBody!,
                args[2]!.bindingBody!, args[3]!, args[4]!].map fun e => toString e.getAppFn.constName!
  IO.println s!"UTF8OPEN {head.getAppNumArgs} {String.intercalate " " names}"
def knownText : String := "abc"

#eval show CoreM Unit from do
  let env ← getEnv
  let field := fun x => mkProj ``String 0 x
  let known := field (mkConst ``knownText)
  let unknown := field (mkConst ``unknownText)
  let literal := field (mkStrLit "abc")
  for (a, b) in [(unknown, known), (known, unknown), (known, literal)] do
    let _ ← ofExceptKernelException (Kernel.check env {} a)
    let _ ← ofExceptKernelException (Kernel.check env {} b)
    let same ← ofExceptKernelException (Kernel.isDefEq env {} a b)
    IO.println s!"STRPROJ {same}"

#eval show CoreM Unit from do
  let env ← getEnv
  let neutral := mkConst ``unknownText
  let bytes := mkProj ``String 0 neutral
  let valid := mkProj ``String 1 neutral
  let rebuilt := mkApp2 (mkConst ``String.ofByteArray) bytes valid
  let neutralType ← ofExceptKernelException (Kernel.check env {} neutral)
  let rebuiltType ← ofExceptKernelException (Kernel.check env {} rebuilt)
  let sameTypes ← ofExceptKernelException (Kernel.isDefEq env {} neutralType rebuiltType)
  let forward ← ofExceptKernelException (Kernel.isDefEq env {} neutral rebuilt)
  let reverse ← ofExceptKernelException (Kernel.isDefEq env {} rebuilt neutral)
  let literal ← ofExceptKernelException (Kernel.isDefEq env {} neutral (mkStrLit ""))
  IO.println s!"STRETA {sameTypes} {forward} {reverse} {literal}"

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
    let motive := mkLambda `s .default (mkConst ``String) (mkConst ``Nat)
    let valid := mkApp (mkConst ``ByteArray.IsValidUTF8) (mkBVar 0)
    let minor := mkLambda `b .default (mkConst ``ByteArray) (mkLambda `h .default valid (mkRawNatLit 7))
    let term := mkApp3 (mkConst ``String.rec [.one]) motive minor (mkStrLit text)
    let _ ← ofExceptKernelException (Kernel.check env {} term)
    let value ← ofExceptKernelException (Kernel.whnf env {} term)
    IO.println s!"STRDEF {text.length} {value == mkRawNatLit 7}"

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let field := mkProj ``String 0 (mkStrLit "a")
  match Kernel.whnf env {} field with
  | .error (.unknownConstant _ name) => IO.println s!"BARESTR {name}"
  | .error _ => IO.println "BARESTR error"
  | .ok v => IO.println s!"BARESTR {v == field}"

-- String.ofList の本体を隠して、リテラルの変換と構造体の η 展開を区別する。
#eval show IO Unit from do
  let mut env ← mkEmptyEnvironment
  let type := mkSort .one
  let n := mkConst ``Nat
  let s := mkConst ``String
  let arrow := fun a b => mkForall `x .default a b
  let ax := fun name levels ty => Declaration.axiomDecl
    { name, levelParams := levels, type := ty, isUnsafe := false }
  let list := fun a => mkApp (mkConst ``List [.zero]) a
  let chars := list (mkConst ``Char)
  let ctor := Constructor.mk `String.mk (arrow n s)
  let decl := Declaration.inductDecl [] 0 [⟨``String, type, [ctor]⟩] false
  for d in [ax ``Nat [] type, ax ``Char [] type, ax ``List [`u] (arrow type type),
            ax ``List.nil [`u] (arrow type (list (mkBVar 0))), decl,
            ax ``String.ofList [] (arrow chars s)] do
    let .ok next := env.addDeclCore 0 10000 d none | throw <| IO.userError "String environment"
    env := next
  let nil := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Char)
  let motive := mkLambda `x .default s n
  let branch := mkLambda `x .default n (mkRawNatLit 7)
  for (label, major) in [("literal", mkStrLit ""), ("explicit", mkApp (mkConst ``String.ofList) nil),
                         ("ctor", mkApp (mkConst `String.mk) (mkRawNatLit 0))] do
    let term := mkApp3 (mkConst `String.rec [.one]) motive branch major
    unless (Kernel.check env {} term).isOk do throw <| IO.userError s!"invalid String.rec {label}"
    let .ok result := Kernel.whnf env {} term | throw <| IO.userError "String.rec"
    IO.println s!"STRREC {label} {result == term} {result == mkRawNatLit 7}"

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
