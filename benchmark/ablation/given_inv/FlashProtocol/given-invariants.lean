invariant [TypeOK_memData]
  isData memData

invariant [TypeOK_currData]
  isData currData

invariant [TypeOK_prevData]
  isData prevData

invariant [TypeOK_cacheData]
  ∀ N, isData (cacheData N) ∨ cacheData N = Undef

invariant [TypeOK_uniData]
  ∀ N, isData (uniData N) ∨ uniData N = Undef

invariant [TypeOK_wbData]
  isData wbData ∨ wbData = Undef

invariant [TypeOK_shwbData]
  isData shwbData ∨ shwbData = Undef

invariant [TypeOK_shrSet]
  ¬ dirShrSetUndef

invariant [TypeOK_invSet]
  ¬ dirInvSetUndef

invariant [TypeOK_uniCmd]
  ∀ N, uniCmd N ≠ UNI_Undef

invariant [TypeOK_fwdCmd]
  fwdCmd ≠ UNI_Undef

invariant [UndefFields_dirHeadPtr]
  ¬ dirHeadPtrDef → dirHeadPtr = undefNode

invariant [UndefFields_uniProc]
  ∀ N, ¬ uniProcDef N → uniProc N = undefNode

invariant [UndefFields_wbProc]
  ¬ wbProcDef → wbProc = undefNode

invariant [UndefFields_shwbProc]
  ¬ shwbProcDef → shwbProc = undefNode

invariant [UndefFields_pendReqSrc]
  ¬ pendReqSrcDef → pendReqSrc = undefNode

invariant [UndefFields_fwdSrc]
  ¬ fwdSrcDef → fwdSrc = undefNode

-- InvOwner_E, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_E_headVld]
  ∀ p, p ≠ Home → cacheState p = CACHE_E → dirHeadVld

invariant [InvOwner_E_head]
  ∀ p, p ≠ Home → cacheState p = CACHE_E → ((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p)))

-- InvOwner_PutX, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_PutX_headVld]
  ∀ p, p ≠ Home → uniCmd p = UNI_PutX → dirHeadVld

invariant [InvOwner_PutX_head]
  ∀ p, p ≠ Home → uniCmd p = UNI_PutX → ((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p)))

-- InvOwner_Wb, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_Wb_procDef]
  wbCmd = WB_Wb → wbProcDef

invariant [InvOwner_Wb_procNotHome]
  wbCmd = WB_Wb → ¬ (wbProcDef ∧ wbProc = Home)

invariant [InvOwner_Wb_headVld]
  wbCmd = WB_Wb → dirHeadVld

invariant [InvOwner_Wb_head]
  wbCmd = WB_Wb → (((dirHeadPtrDef ∧ wbProcDef ∧ dirHeadPtr = wbProc) ∨ (¬ dirHeadPtrDef ∧ ¬ wbProcDef)) ∨ (shwbCmd = SHWB_FAck ∧ ((shwbProcDef ∧ wbProcDef ∧ shwbProc = wbProc) ∨ (¬ shwbProcDef ∧ ¬ wbProcDef))))

-- InvOwner_Fwd, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_Fwd_headVld]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → dirHeadVld

invariant [InvOwner_Fwd_head]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → ((dirHeadPtrDef ∧ uniProcDef n ∧ dirHeadPtr = uniProc n) ∨ (¬ dirHeadPtrDef ∧ ¬ uniProcDef n))

invariant [InvOwner_FAck]
  shwbCmd = SHWB_FAck → dirDirty → (cacheState shwbProc = CACHE_E ∨ uniCmd shwbProc = UNI_PutX ∨ (wbCmd = WB_Wb ∧ ((wbProcDef ∧ shwbProcDef ∧ wbProc = shwbProc) ∨ (¬ wbProcDef ∧ ¬ shwbProcDef))))

invariant [InvHome_inv]
  invMsgCmd Home = INV_None

invariant [InvHome_rp]
  rpMsgCmd Home = RP_None

invariant [InvHome_shr]
  ¬ dirShrSet Home

invariant [InvHome_invSet]
  ¬ dirInvSet Home

-- InvDir_head, split: each clause below is one conjunct of the source clause.
invariant [InvDir_head_def]
  dirHeadVld → dirHeadPtrDef

invariant [InvDir_head_notHome]
  dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)

invariant [InvDir_shrVld]
  dirShrVld → dirHeadVld

invariant [InvDir_shrSet]
  ¬ dirShrVld → ∀ q, ¬ dirShrSet q

invariant [InvDir_dirty]
  dirDirty → ¬ dirShrVld

invariant [InvDir_dirtyRemote]
  dirDirty ∧ ¬ dirLocal → dirHeadVld

invariant [InvDir_dirtyLocal]
  dirDirty ∧ dirLocal → cacheState Home = CACHE_E

-- InvDir_homeE, split: each clause below is one conjunct of the source clause.
invariant [InvDir_homeE_dirty]
  cacheState Home = CACHE_E → dirDirty

invariant [InvDir_homeE_local]
  cacheState Home = CACHE_E → dirLocal

-- InvDir_homeS, split: each clause below is one conjunct of the source clause.
invariant [InvDir_homeS_local]
  cacheState Home = CACHE_S → dirLocal

invariant [InvDir_homeS_dirty]
  cacheState Home = CACHE_S → ¬ dirDirty

invariant [InvDir_homeS_coll]
  cacheState Home = CACHE_S → ¬ collecting

-- InvProcUni, split: each clause below is one conjunct of the source clause.
invariant [InvProcUni_none]
  ∀ n, (procCmd n = NODE_None ↔ uniCmd n = UNI_None)

invariant [InvProcUni_get]
  ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_Put) → procCmd n = NODE_Get

invariant [InvProcUni_getX]
  ∀ n, (uniCmd n = UNI_GetX ∨ uniCmd n = UNI_PutX) → procCmd n = NODE_GetX

invariant [InvProcUni_marked]
  ∀ n, invMarked n → procCmd n = NODE_Get

invariant [InvProcUni_cache]
  ∀ n, procCmd n ≠ NODE_None → cacheState n = CACHE_I

invariant [InvProcUni_procDef]
  ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProcDef n

invariant [InvProcUni_procSelf]
  ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → ¬ (uniProcDef n ∧ uniProc n = n)

invariant [InvProcUni_put]
  ∀ n, (uniCmd n = UNI_Put ∧ n ≠ Home) → rpMsgCmd n = RP_None

invariant [InvProcUni_fwdGet]
  ∀ n, (((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) ∧ uniCmd n = UNI_Get) → rpMsgCmd n = RP_None

-- InvFwd, split: each clause below is one conjunct of the source clause.
invariant [InvFwd_pending]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirPending

invariant [InvFwd_local]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ dirLocal

invariant [InvFwd_coll]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ collecting

invariant [InvFwd_srcDef]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → pendReqSrcDef

invariant [InvFwd_src]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → pendReqSrc = n

invariant [InvFwd_cmd]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → fwdCmd = uniCmd n

invariant [InvFwd_nakc]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → nakcCmd = NAKC_None

invariant [InvFwd_shwb]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → shwbCmd = SHWB_None

invariant [InvFwd_home]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

invariant [InvFwdCmd_range]
  fwdCmd = UNI_None ∨ fwdCmd = UNI_Get ∨ fwdCmd = UNI_GetX

-- InvFwdCmd_src, split: each clause below is one conjunct of the source clause.
invariant [InvFwdCmd_src_def]
  fwdCmd ≠ UNI_None → pendReqSrcDef

invariant [InvFwdCmd_src_fwd]
  fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))

invariant [InvPending_iff]
  dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))

-- InvPending_coll, split: each clause below is one conjunct of the source clause.
invariant [InvPending_coll_fwd]
  collecting → fwdCmd = UNI_None

invariant [InvPending_coll_nakc]
  collecting → nakcCmd = NAKC_None

invariant [InvPending_coll_shwb]
  collecting → shwbCmd = SHWB_None

invariant [InvPending_coll_home]
  collecting → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

-- InvPending_nakc, split: each clause below is one conjunct of the source clause.
invariant [InvPending_nakc_shwb]
  nakcCmd = NAKC_Nakc → shwbCmd = SHWB_None

invariant [InvPending_nakc_home]
  nakcCmd = NAKC_Nakc → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

-- InvPending_shwb, split: each clause below is one conjunct of the source clause.
invariant [InvPending_shwb_home]
  shwbCmd ≠ SHWB_None → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

invariant [InvPending_shwb_procDef]
  shwbCmd ≠ SHWB_None → shwbProcDef

invariant [InvPending_shwb_procNotHome]
  shwbCmd ≠ SHWB_None → ¬ (shwbProcDef ∧ shwbProc = Home)

-- InvColl, split: each clause below is one conjunct of the source clause.
invariant [InvColl_shrVld]
  collecting → ¬ dirShrVld

invariant [InvColl_invSet]
  collecting → ∃ q, dirInvSet q

invariant [InvColl_fwdHomeDef]
  collecting → ∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → uniProcDef q

invariant [InvColl_fwdHome]
  collecting → ∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → uniProc q = Home

invariant [InvColl_putXHomeDef]
  collecting → ∀ q, uniCmd q = UNI_PutX → uniProcDef q

invariant [InvColl_putXHome]
  collecting → ∀ q, uniCmd q = UNI_PutX → uniProc q = Home

invariant [InvColl_putXSrcDef]
  collecting → ∀ q, uniCmd q = UNI_PutX → pendReqSrcDef

invariant [InvColl_putXSrc]
  collecting → ∀ q, uniCmd q = UNI_PutX → pendReqSrc = q

invariant [InvInvMsg]
  ∀ p, invMsgCmd p ≠ INV_None ↔ (collecting ∧ dirInvSet p)

-- InvExcl_E, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_E_dirty]
  ∀ p, cacheState p = CACHE_E → dirDirty

invariant [InvExcl_E_wb]
  ∀ p, cacheState p = CACHE_E → ¬ wbCmd = WB_Wb

invariant [InvExcl_E_shwb]
  ∀ p, cacheState p = CACHE_E → ¬ shwbCmd = SHWB_ShWb

invariant [InvExcl_E_homePut]
  ∀ p, cacheState p = CACHE_E → ¬ uniCmd Home = UNI_Put

invariant [InvExcl_E_putX]
  ∀ p, cacheState p = CACHE_E → ∀ q, ¬ uniCmd q = UNI_PutX

invariant [InvExcl_E_excl]
  ∀ p, cacheState p = CACHE_E → ∀ q, q ≠ p → ¬ cacheState q = CACHE_E

-- InvExcl_PutX, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_PutX_dirty]
  ∀ p, uniCmd p = UNI_PutX → dirDirty

invariant [InvExcl_PutX_wb]
  ∀ p, uniCmd p = UNI_PutX → ¬ wbCmd = WB_Wb

invariant [InvExcl_PutX_shwb]
  ∀ p, uniCmd p = UNI_PutX → ¬ shwbCmd = SHWB_ShWb

invariant [InvExcl_PutX_homePut]
  ∀ p, uniCmd p = UNI_PutX → ¬ uniCmd Home = UNI_Put

invariant [InvExcl_PutX_excl]
  ∀ p, uniCmd p = UNI_PutX → ∀ q, q ≠ p → ¬ uniCmd q = UNI_PutX

-- InvExcl_Wb, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_Wb_dirty]
  wbCmd = WB_Wb → dirDirty

invariant [InvExcl_Wb_shwb]
  wbCmd = WB_Wb → ¬ shwbCmd = SHWB_ShWb

invariant [InvExcl_Wb_homePut]
  wbCmd = WB_Wb → ¬ uniCmd Home = UNI_Put

-- InvExcl_ShWb, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_ShWb_dirty]
  shwbCmd = SHWB_ShWb → dirDirty

invariant [InvExcl_ShWb_homePut]
  shwbCmd = SHWB_ShWb → ¬ uniCmd Home = UNI_Put

invariant [InvExcl_HomePut]
  uniCmd Home = UNI_Put → dirDirty

invariant [InvData_E]
  ∀ p, cacheState p = CACHE_E → cacheData p = currData

invariant [InvData_PutX]
  ∀ p, uniCmd p = UNI_PutX → uniData p = currData

invariant [InvData_Wb]
  wbCmd = WB_Wb → wbData = currData

invariant [InvData_ShWb]
  shwbCmd = SHWB_ShWb → shwbData = currData

invariant [InvData_HomePut]
  uniCmd Home = UNI_Put → uniData Home = currData

invariant [InvData_mem]
  ¬ dirDirty → memData = currData

-- InvData_S, split: each clause below is one conjunct of the source clause.
invariant [InvData_S_coll]
  ∀ p, cacheState p = CACHE_S → collecting → cacheData p = prevData

invariant [InvData_S_noColl]
  ∀ p, cacheState p = CACHE_S → ¬ collecting → cacheData p = currData

-- InvData_Put, split: each clause below is one conjunct of the source clause.
invariant [InvData_Put_coll]
  ∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → collecting → uniData p = prevData

invariant [InvData_Put_noColl]
  ∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → ¬ collecting → uniData p = currData

invariant [InvShare_S]
  ∀ q, cacheState q = CACHE_S → (¬ dirDirty ∨ collecting ∨ shwbCmd = SHWB_ShWb ∨ uniCmd Home = UNI_Put)

invariant [InvShare_SColl]
  ∀ q, q ≠ Home → (cacheState q = CACHE_S ∧ collecting) → invMsgCmd q = INV_Inv

invariant [InvShare_SNoColl]
  ∀ q, q ≠ Home → (cacheState q = CACHE_S ∧ ¬ collecting) →
    (dirHeadVld ∧ (dirHeadPtrDef ∧ dirHeadPtr = q)) ∨ (dirShrSet q ∧ rpMsgCmd q = RP_None) ∨ (shwbCmd = SHWB_ShWb ∧ (shwbProcDef ∧ shwbProc = q) ∧ rpMsgCmd q = RP_None)

invariant [InvShare_PutColl]
  ∀ q, q ≠ Home → (uniCmd q = UNI_Put ∧ ¬ invMarked q ∧ collecting) → invMsgCmd q = INV_Inv

invariant [InvShare_PutNoColl]
  ∀ q, q ≠ Home → (uniCmd q = UNI_Put ∧ ¬ invMarked q ∧ ¬ collecting) →
    (¬ dirDirty ∧ ((dirHeadVld ∧ (dirHeadPtrDef ∧ dirHeadPtr = q)) ∨ (dirShrSet q ∧ rpMsgCmd q = RP_None))) ∨ (shwbCmd = SHWB_ShWb ∧ (shwbProcDef ∧ shwbProc = q))

