/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive nodeCmd | NODE_None | NODE_Get | NODE_GetX
inductive cacheMode | CACHE_I | CACHE_S | CACHE_E
inductive uniCmdU | UNI_Undef | UNI_None | UNI_Get | UNI_GetX | UNI_Put | UNI_PutX | UNI_Nak
inductive invCmdT | INV_None | INV_Inv | INV_InvAck
inductive rpCmdT | RP_None | RP_Replace
inductive wbCmdT | WB_None | WB_Wb
inductive shwbCmdT | SHWB_None | SHWB_ShWb | SHWB_FAck
inductive nakcCmdT | NAKC_None | NAKC_Nakc
open nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT

variable {node data : Type}
variable (Home undefNode : node) (Undef : data) (isData : data → Prop)
variable (procCmd : node → nodeCmd) (invMarked : node → Prop) (cacheState : node → cacheMode)
variable (cacheData : node → data)
variable (dirPending dirLocal dirDirty dirHeadVld dirHeadPtrDef dirShrVld : Prop) (dirHeadPtr : node)
variable (dirShrSet dirInvSet : node → Prop) (dirShrSetUndef dirInvSetUndef : Prop) (memData : data)
variable (uniCmd : node → uniCmdU) (uniProc : node → node) (uniProcDef : node → Prop)
variable (uniData : node → data) (invMsgCmd : node → invCmdT) (rpMsgCmd : node → rpCmdT)
variable (wbCmd : wbCmdT) (wbProc : node) (wbProcDef : Prop) (wbData : data)
variable (shwbCmd : shwbCmdT) (shwbProc : node) (shwbProcDef : Prop) (shwbData : data)
variable (nakcCmd : nakcCmdT) (currData prevData : data)
variable (pendReqSrc : node) (pendReqSrcDef : Prop) (collecting : Prop)
variable (fwdCmd : uniCmdU) (fwdSrc : node) (fwdSrcDef : Prop)

theorem split_InvOwner_E :
  (∀ p, p ≠ Home → cacheState p = CACHE_E → (dirHeadVld) ∧ (((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p))))) ↔
  ((∀ p, p ≠ Home → cacheState p = CACHE_E → dirHeadVld) ∧ (∀ p, p ≠ Home → cacheState p = CACHE_E → ((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p))))) := by
  grind

theorem split_InvOwner_PutX :
  (∀ p, p ≠ Home → uniCmd p = UNI_PutX → (dirHeadVld) ∧ (((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p))))) ↔
  ((∀ p, p ≠ Home → uniCmd p = UNI_PutX → dirHeadVld) ∧ (∀ p, p ≠ Home → uniCmd p = UNI_PutX → ((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p))))) := by
  grind

theorem split_InvOwner_Wb :
  (wbCmd = WB_Wb → (wbProcDef) ∧ (¬ (wbProcDef ∧ wbProc = Home)) ∧ (dirHeadVld) ∧ ((((dirHeadPtrDef ∧ wbProcDef ∧ dirHeadPtr = wbProc) ∨ (¬ dirHeadPtrDef ∧ ¬ wbProcDef)) ∨ (shwbCmd = SHWB_FAck ∧ ((shwbProcDef ∧ wbProcDef ∧ shwbProc = wbProc) ∨ (¬ shwbProcDef ∧ ¬ wbProcDef)))))) ↔
  ((wbCmd = WB_Wb → wbProcDef) ∧ (wbCmd = WB_Wb → ¬ (wbProcDef ∧ wbProc = Home)) ∧ (wbCmd = WB_Wb → dirHeadVld) ∧ (wbCmd = WB_Wb → (((dirHeadPtrDef ∧ wbProcDef ∧ dirHeadPtr = wbProc) ∨ (¬ dirHeadPtrDef ∧ ¬ wbProcDef)) ∨ (shwbCmd = SHWB_FAck ∧ ((shwbProcDef ∧ wbProcDef ∧ shwbProc = wbProc) ∨ (¬ shwbProcDef ∧ ¬ wbProcDef)))))) := by
  grind

theorem split_InvOwner_Fwd :
  (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → (dirHeadVld) ∧ (((dirHeadPtrDef ∧ uniProcDef n ∧ dirHeadPtr = uniProc n) ∨ (¬ dirHeadPtrDef ∧ ¬ uniProcDef n)))) ↔
  ((∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → dirHeadVld) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → ((dirHeadPtrDef ∧ uniProcDef n ∧ dirHeadPtr = uniProc n) ∨ (¬ dirHeadPtrDef ∧ ¬ uniProcDef n)))) := by
  grind

theorem split_InvDir_head :
  (dirHeadVld → (dirHeadPtrDef) ∧ (¬ (dirHeadPtrDef ∧ dirHeadPtr = Home))) ↔
  ((dirHeadVld → dirHeadPtrDef) ∧ (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home))) := by
  grind

theorem split_InvDir_homeE :
  (cacheState Home = CACHE_E → (dirDirty) ∧ (dirLocal)) ↔
  ((cacheState Home = CACHE_E → dirDirty) ∧ (cacheState Home = CACHE_E → dirLocal)) := by
  grind

theorem split_InvDir_homeS :
  (cacheState Home = CACHE_S → (dirLocal) ∧ (¬ dirDirty) ∧ (¬ collecting)) ↔
  ((cacheState Home = CACHE_S → dirLocal) ∧ (cacheState Home = CACHE_S → ¬ dirDirty) ∧ (cacheState Home = CACHE_S → ¬ collecting)) := by
  grind

theorem split_InvProcUni :
  (∀ n, ((procCmd n = NODE_None ↔ uniCmd n = UNI_None)) ∧ ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_Put) → procCmd n = NODE_Get) ∧ ((uniCmd n = UNI_GetX ∨ uniCmd n = UNI_PutX) → procCmd n = NODE_GetX) ∧ (invMarked n → procCmd n = NODE_Get) ∧ (procCmd n ≠ NODE_None → cacheState n = CACHE_I) ∧ ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProcDef n) ∧ ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → ¬ (uniProcDef n ∧ uniProc n = n)) ∧ ((uniCmd n = UNI_Put ∧ n ≠ Home) → rpMsgCmd n = RP_None) ∧ ((((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) ∧ uniCmd n = UNI_Get) → rpMsgCmd n = RP_None)) ↔
  ((∀ n, (procCmd n = NODE_None ↔ uniCmd n = UNI_None)) ∧ (∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_Put) → procCmd n = NODE_Get) ∧ (∀ n, (uniCmd n = UNI_GetX ∨ uniCmd n = UNI_PutX) → procCmd n = NODE_GetX) ∧ (∀ n, invMarked n → procCmd n = NODE_Get) ∧ (∀ n, procCmd n ≠ NODE_None → cacheState n = CACHE_I) ∧ (∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProcDef n) ∧ (∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → ¬ (uniProcDef n ∧ uniProc n = n)) ∧ (∀ n, (uniCmd n = UNI_Put ∧ n ≠ Home) → rpMsgCmd n = RP_None) ∧ (∀ n, (((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) ∧ uniCmd n = UNI_Get) → rpMsgCmd n = RP_None)) := by
  grind

theorem split_InvFwd :
  (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → (dirPending) ∧ (¬ dirLocal) ∧ (¬ collecting) ∧ (pendReqSrcDef) ∧ (pendReqSrc = n) ∧ (fwdCmd = uniCmd n) ∧ (nakcCmd = NAKC_None) ∧ (shwbCmd = SHWB_None) ∧ (¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ↔
  ((∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirPending) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ dirLocal) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ collecting) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → pendReqSrcDef) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → pendReqSrc = n) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → fwdCmd = uniCmd n) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → nakcCmd = NAKC_None) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → shwbCmd = SHWB_None) ∧ (∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) := by
  grind

theorem split_InvFwdCmd_src :
  (fwdCmd ≠ UNI_None → (pendReqSrcDef) ∧ (((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home)))) ↔
  ((fwdCmd ≠ UNI_None → pendReqSrcDef) ∧ (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home)))) := by
  grind

theorem split_InvPending_coll :
  (collecting → (fwdCmd = UNI_None) ∧ (nakcCmd = NAKC_None) ∧ (shwbCmd = SHWB_None) ∧ (¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ↔
  ((collecting → fwdCmd = UNI_None) ∧ (collecting → nakcCmd = NAKC_None) ∧ (collecting → shwbCmd = SHWB_None) ∧ (collecting → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) := by
  grind

theorem split_InvPending_nakc :
  (nakcCmd = NAKC_Nakc → (shwbCmd = SHWB_None) ∧ (¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ↔
  ((nakcCmd = NAKC_Nakc → shwbCmd = SHWB_None) ∧ (nakcCmd = NAKC_Nakc → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) := by
  grind

theorem split_InvPending_shwb :
  (shwbCmd ≠ SHWB_None → (¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)) ∧ (shwbProcDef) ∧ (¬ (shwbProcDef ∧ shwbProc = Home))) ↔
  ((shwbCmd ≠ SHWB_None → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)) ∧ (shwbCmd ≠ SHWB_None → shwbProcDef) ∧ (shwbCmd ≠ SHWB_None → ¬ (shwbProcDef ∧ shwbProc = Home))) := by
  grind

theorem split_InvColl :
  (collecting → (¬ dirShrVld) ∧ (∃ q, dirInvSet q) ∧ (∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → (uniProcDef q ∧ uniProc q = Home)) ∧ (∀ q, uniCmd q = UNI_PutX → (uniProcDef q ∧ uniProc q = Home) ∧ (pendReqSrcDef ∧ pendReqSrc = q))) ↔
  ((collecting → ¬ dirShrVld) ∧ (collecting → ∃ q, dirInvSet q) ∧ (collecting → ∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → uniProcDef q) ∧ (collecting → ∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → uniProc q = Home) ∧ (collecting → ∀ q, uniCmd q = UNI_PutX → uniProcDef q) ∧ (collecting → ∀ q, uniCmd q = UNI_PutX → uniProc q = Home) ∧ (collecting → ∀ q, uniCmd q = UNI_PutX → pendReqSrcDef) ∧ (collecting → ∀ q, uniCmd q = UNI_PutX → pendReqSrc = q)) := by
  grind

theorem split_InvExcl_E :
  (∀ p, cacheState p = CACHE_E → (dirDirty) ∧ (¬ wbCmd = WB_Wb) ∧ (¬ shwbCmd = SHWB_ShWb) ∧ (¬ uniCmd Home = UNI_Put) ∧ (∀ q, ¬ uniCmd q = UNI_PutX) ∧ (∀ q, q ≠ p → ¬ cacheState q = CACHE_E)) ↔
  ((∀ p, cacheState p = CACHE_E → dirDirty) ∧ (∀ p, cacheState p = CACHE_E → ¬ wbCmd = WB_Wb) ∧ (∀ p, cacheState p = CACHE_E → ¬ shwbCmd = SHWB_ShWb) ∧ (∀ p, cacheState p = CACHE_E → ¬ uniCmd Home = UNI_Put) ∧ (∀ p, cacheState p = CACHE_E → ∀ q, ¬ uniCmd q = UNI_PutX) ∧ (∀ p, cacheState p = CACHE_E → ∀ q, q ≠ p → ¬ cacheState q = CACHE_E)) := by
  grind

theorem split_InvExcl_PutX :
  (∀ p, uniCmd p = UNI_PutX → (dirDirty) ∧ (¬ wbCmd = WB_Wb) ∧ (¬ shwbCmd = SHWB_ShWb) ∧ (¬ uniCmd Home = UNI_Put) ∧ (∀ q, q ≠ p → ¬ uniCmd q = UNI_PutX)) ↔
  ((∀ p, uniCmd p = UNI_PutX → dirDirty) ∧ (∀ p, uniCmd p = UNI_PutX → ¬ wbCmd = WB_Wb) ∧ (∀ p, uniCmd p = UNI_PutX → ¬ shwbCmd = SHWB_ShWb) ∧ (∀ p, uniCmd p = UNI_PutX → ¬ uniCmd Home = UNI_Put) ∧ (∀ p, uniCmd p = UNI_PutX → ∀ q, q ≠ p → ¬ uniCmd q = UNI_PutX)) := by
  grind

theorem split_InvExcl_Wb :
  (wbCmd = WB_Wb → (dirDirty) ∧ (¬ shwbCmd = SHWB_ShWb) ∧ (¬ uniCmd Home = UNI_Put)) ↔
  ((wbCmd = WB_Wb → dirDirty) ∧ (wbCmd = WB_Wb → ¬ shwbCmd = SHWB_ShWb) ∧ (wbCmd = WB_Wb → ¬ uniCmd Home = UNI_Put)) := by
  grind

theorem split_InvExcl_ShWb :
  (shwbCmd = SHWB_ShWb → (dirDirty) ∧ (¬ uniCmd Home = UNI_Put)) ↔
  ((shwbCmd = SHWB_ShWb → dirDirty) ∧ (shwbCmd = SHWB_ShWb → ¬ uniCmd Home = UNI_Put)) := by
  grind

theorem split_InvData_S :
  (∀ p, cacheState p = CACHE_S → (collecting → cacheData p = prevData) ∧ (¬ collecting → cacheData p = currData)) ↔
  ((∀ p, cacheState p = CACHE_S → collecting → cacheData p = prevData) ∧ (∀ p, cacheState p = CACHE_S → ¬ collecting → cacheData p = currData)) := by
  grind

theorem split_InvData_Put :
  (∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → (collecting → uniData p = prevData) ∧ (¬ collecting → uniData p = currData)) ↔
  ((∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → collecting → uniData p = prevData) ∧ (∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → ¬ collecting → uniData p = currData)) := by
  grind

