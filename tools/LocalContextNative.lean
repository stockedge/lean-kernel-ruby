import Lean
open Lean

@[extern "lean_ruby_kernel_local_ctx_signature"]
opaque kernelLocalContextSignature (type value : @& Expr) : UInt16

@[extern "lean_ruby_kernel_local_ctx_rec_signature"]
opaque kernelLocalContextRecSignature (type value : @& Expr) : UInt8

unsafe def main : IO Unit := do
  IO.println s!"LOCALCTX {kernelLocalContextSignature (mkConst ``Nat) (mkRawNatLit 0)}"
  IO.println s!"LOCALCTXREC {kernelLocalContextRecSignature (mkConst ``Nat) (mkRawNatLit 0)}"
