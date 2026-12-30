import Lean
open Lean

private def slotIndex? (lctx : LocalContext) (index : Nat) : String :=
  match lctx.getAt? index with
  | some decl => toString decl.index
  | none => "none"

private def findIndex? (lctx : LocalContext) (id : FVarId) : String :=
  match lctx.find? id with
  | some decl => toString decl.index
  | none => "none"

private def nm (s : String) : Name := Name.mkSimple s

private partial def nameShape : Name → String
  | .anonymous => "A"
  | .str parent text => s!"S({nameShape parent},{text})"
  | .num parent index => s!"N({nameShape parent},{index})"

#eval show CoreM Unit from do
  let nat := mkConst (nm "Nat")
  let zero := mkRawNatLit 0
  let xId : FVarId := ⟨nm "slotX"⟩
  let yId : FVarId := ⟨nm "slotY"⟩
  let zId : FVarId := ⟨nm "slotZ"⟩
  let wId : FVarId := ⟨nm "slotW"⟩
  let empty : LocalContext := {}
  let one := empty.mkLocalDecl xId (nm "shared") nat
  let two := one.mkLetDecl yId (nm "shared") nat zero
  let three := two.mkLocalDecl zId (nm "z") nat
  IO.println s!"SLOT initial {three.numIndices} {findIndex? three xId} {findIndex? three yId} {findIndex? three zId}"
  let sparse := three.erase yId
  let shared := (sparse.findFromUserName? (nm "shared")).map LocalDecl.index |>.getD 99
  IO.println s!"SLOT sparse {sparse.numIndices} {slotIndex? sparse 0} {slotIndex? sparse 1} {slotIndex? sparse 2} {findIndex? sparse yId} {findIndex? sparse zId} {shared}"
  let appended := sparse.mkLocalDecl wId (nm "w") nat
  IO.println s!"SLOT appended {appended.numIndices} {slotIndex? appended 1} {slotIndex? appended 3} {findIndex? appended wId}"
  let tailErased := appended.erase wId
  let lastErased := tailErased.erase zId
  IO.println s!"SLOT trim {tailErased.numIndices} {lastErased.numIndices} {lastErased.getFVarIds.size}"
  let fullyErased := lastErased.erase xId
  IO.println s!"SLOT empty {fullyErased.numIndices} {fullyErased.isEmpty}"
  let missingId : FVarId := ⟨nm "missing"⟩
  let unchanged := three.erase missingId
  IO.println s!"SLOT missing {unchanged.numIndices} {findIndex? unchanged xId}"
  let hidden := empty.mkLetDecl yId (nm "hidden") nat zero true
  let decl := hidden.get! yId
  let y := mkFVar yId
  let hiddenLet := mkLet (nm "hidden") nat zero (mkBVar 0) true
  let generalized := mkForall (nm "hidden") BinderInfo.default nat (mkBVar 0)
  IO.println s!"SLOT nondep {decl.isLet} {decl.value?.isSome} {(decl.value? (allowNondep := true)).isSome} {hidden.mkForall #[y] y == hiddenLet} {hidden.mkForall #[y] y (generalizeNondepLet := true) == generalized} {hidden.mkForall #[y] nat == nat}"
  let duplicate := empty.mkLocalDecl xId (nm "first") nat |>.mkLocalDecl xId (nm "second") nat
  let duplicateErased := duplicate.erase xId
  IO.println s!"SLOT duplicate {duplicate.numIndices} {findIndex? duplicate xId} {slotIndex? duplicate 0} {slotIndex? duplicate 1}"
  IO.println s!"SLOT duplicate-erased {duplicateErased.numIndices} {duplicateErased.isEmpty} {slotIndex? duplicateErased 0} {duplicateErased.getFVarIds.size}"
  let bindingCtx := empty.mkLocalDecl xId (nm "x") nat |>.mkLetDecl yId (nm "y") nat zero
  let x := mkFVar xId
  let y := mkFVar yId
  let term := mkApp (mkApp (mkConst (nm "Nat.add")) x) y
  let body := mkApp (mkApp (mkConst (nm "Nat.add")) (mkBVar 1)) (mkBVar 0)
  let expected := mkForall (nm "x") BinderInfo.default nat
    (mkLet (nm "y") nat zero body)
  let expectedLam := mkLambda (nm "x") BinderInfo.default nat (mkLet (nm "y") nat zero body)
  IO.println s!"SLOT binding {bindingCtx.mkForall #[x, y] term == expected} {bindingCtx.mkLambda #[x, y] term == expectedLam}"
  let unusedLet := empty.mkLetDecl yId (nm "unused") nat zero
  IO.println s!"SLOT dead-let {unusedLet.mkForall #[y] nat == nat} {unusedLet.mkForall #[y] nat (usedLetOnly := false) == mkLet (nm "unused") nat zero nat}"
  let aux := empty.mkAuxDecl xId (nm "aux") nat (nm "ModuleAux")
  let auxDecl := aux.get! xId
  let erasedAux := aux.erase xId
  IO.println s!"SLOT auxiliary {aux.numIndices} {auxDecl.isAuxDecl} {aux.auxDeclToFullName.get? xId |>.getD (nm "none")} {erasedAux.numIndices} {erasedAux.isEmpty} {(erasedAux.auxDeclToFullName.get? xId).isSome}"
  let names := empty.mkLocalDecl xId (nm "shared") nat |>.mkLocalDecl yId (nm "shared") nat
  let renamedId := names.setUserName yId (nm "new")
  let renamedName := names.renameUserName (nm "shared") (nm "moved")
  let unusedName := (names.mkLocalDecl zId (nm "shared_1") nat).getUnusedName (nm "shared")
  let oldLookup := (names.findFromUserName? (nm "shared")).map LocalDecl.index |>.getD 99
  let idLookup := (renamedId.findFromUserName? (nm "new")).map LocalDecl.index |>.getD 99
  let renamedLookup := (renamedName.findFromUserName? (nm "moved")).map LocalDecl.index |>.getD 99
  let oldAfterSet := (renamedId.findFromUserName? (nm "shared")).map LocalDecl.index |>.getD 99
  let oldAfterRename := (renamedName.findFromUserName? (nm "shared")).map LocalDecl.index |>.getD 99
  IO.println s!"SLOT names {oldLookup} {oldAfterSet} {idLookup} {oldAfterRename} {renamedLookup} {unusedName}"
  let updated := three.setType xId (mkSort Level.one) |>.setBinderInfo xId BinderInfo.implicit |>.setKind zId .implDetail
  let updatedLet := two.modifyLocalDecl yId fun decl => decl.setValue (mkRawNatLit 1) |>.setNondep true
  let modifiedAll := three.modifyLocalDecls fun decl => decl.setKind .implDetail
  IO.println s!"SLOT modify {(updated.get! xId).type == mkSort Level.one} {(updated.get! xId).binderInfo == BinderInfo.implicit} {(updated.get! zId).kind == .implDetail} {(updatedLet.get! yId).value? (allowNondep := true) == some (mkRawNatLit 1)} {(updatedLet.get! yId).isNondep} {modifiedAll.size} {(modifiedAll.get! zId).kind == .implDetail}"
  let modifiedSparse := three.erase yId |>.modifyLocalDecls fun decl => decl.setKind .implDetail
  IO.println s!"SLOT modify-sparse {modifiedSparse.numIndices} {(modifiedSparse.getAt? 1).isNone} {modifiedSparse.size} {(modifiedSparse.get! zId).kind == .implDetail}"
  match (nm "shared").appendIndexAfter 1 with
  | .str parent text => IO.println s!"NAME str {parent} {text}"
  | .num parent index => IO.println s!"NAME num {parent} {index}"
  | .anonymous => IO.println "NAME anonymous"
  let dotted : Name := .str .anonymous "literal.dot"
  let hierarchical : Name := .str (.str .anonymous "literal") "dot"
  let ctxA : Name := .str .anonymous "CtxA"
  let ctxB : Name := .str .anonymous "CtxB"
  let ctxNested : Name := .str (.str .anonymous "CtxA") "Nested"
  let macro1 := addMacroScope ctxA dotted 2
  let macro2 := addMacroScope ctxA macro1 3
  let macro3 := addMacroScope ctxB macro2 4
  let macro4 := addMacroScope ctxNested macro3 8
  let literalAt : Name := .str .anonymous "prefix_@suffix"
  let literalHyg : Name := .str .anonymous "prefix_hygSuffix"
  let literalBoth : Name := .str (.str .anonymous "prefix_@suffix") "prefix_hygSuffix"
  let macroAt := addMacroScope ctxA literalAt 5
  let macroHyg := addMacroScope ctxA literalHyg 6
  let macroBoth := addMacroScope ctxA literalBoth 7
  let macroCtx : LocalContext := empty.mkLocalDecl xId macro1 nat
  let unusedCtx := empty.mkLocalDecl xId dotted nat
    |>.mkLocalDecl yId (dotted.appendIndexAfter 1) nat
  let unused := unusedCtx.getUnusedName macro3
  IO.println s!"NAME macro {dotted != hierarchical} {macro1 != dotted} {macro2 != macro1} {macro3.eraseMacroScopes == dotted} {(macroCtx.findFromUserName? macro1).isSome} {(macroCtx.findFromUserName? dotted).isNone} {unused == dotted.appendIndexAfter 2} {macroAt.eraseMacroScopes == literalAt} {macroHyg.eraseMacroScopes == literalHyg} {macroBoth.eraseMacroScopes == literalBoth}"
  IO.println s!"NAME exact {nameShape macro1} {nameShape macro2} {nameShape macro3} {nameShape macro4} {nameShape unused}"
