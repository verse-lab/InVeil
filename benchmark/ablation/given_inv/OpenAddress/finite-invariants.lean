private def oaRange (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

ghost relation oaTableEmpty (q : Int) := tableEmpty (slotFor q)
ghost function oaTableVal (q : Int) : Int := tableVal (slotFor q)
ghost relation oaHist (f : Int) := inFps maxFp f ∧ history (fpFor f)

theory ghost relation oaEvPcs (p : pcT) := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn

theory ghost relation oaBPcs (p : pcT) := p = PcPick ∨ p = PcPut ∨ p = PcChkSnc ∨ p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas ∨ p = PcDone

theory ghost relation oaWait (p : pcT) := p = PcWaitEv ∨ p = PcEndWEv

theory ghost relation oaInsert (p : pcT) := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas

private def oaRegB (kk lo hi lim : Int) : Bool := decide ((kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1)

private def oaRegC (kk lo hi lim : Int) : Bool := decide ((kk - 1) / (hi - lo) = 0 ∨ lim = 0)

theory ghost relation oaHold (p : pcT) := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv

invariant [OAT_hist]
  ∀ f ∈ [1,maxFp], oaHist f → (inFps maxFp) f

invariant [OAT_fp]
  ∀ w : writer, (inFps maxFp) (fpOf w) ∨ fpOf w = 0

invariant [OAC_fp]
  ∀ w : writer, pcOf w ≠ PcPick → pcOf w ≠ PcDone → (inFps maxFp) (fpOf w)

invariant [OAC_done]
  ∀ w : writer, pcOf w = PcDone → ∀ f ∈ [1,maxFp], (inFps maxFp) f → oaHist f

invariant [OAC_stack]
  ∀ w : writer, (stackFull w ↔ oaEvPcs (pcOf w)) ∧ (stackFull w → savedEi w = 1 ∧ savedEj w = 1 ∧ ¬ savedLoEmpty w ∧ savedLo w = 0)

invariant [OAC_reset]
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ei w = 1 ∧ ej w = 1 ∧ ¬ loEmpty w ∧ lo w = 0

invariant [OAS_ext]
  ∀ i ∈ oaRange 1 (TLA.TSeq.len external), ∀ j ∈ oaRange 1 (TLA.TSeq.len external), i < j → TLA.TSeq.nth external i < TLA.TSeq.nth external j

invariant [OAS_nx]
  ∀ i ∈ oaRange 1 (TLA.TSeq.len newexternal), ∀ j ∈ oaRange 1 (TLA.TSeq.len newexternal), i < j → TLA.TSeq.nth newexternal i < TLA.TSeq.nth newexternal j

invariant [B_ev]
  oaRegB tblK minFp maxFp capL → evict = false

invariant [B_ext]
  oaRegB tblK minFp maxFp capL → external = TLA.TSeq.empty

invariant [B_nx]
  oaRegB tblK minFp maxFp capL → newexternal = TLA.TSeq.empty

invariant [B_wc]
  oaRegB tblK minFp maxFp capL → waitCnt = 0

invariant [B_idx]
  oaRegB tblK minFp maxFp capL → ∀ w : writer, ¬ idxEmpty w

invariant [B_pc]
  oaRegB tblK minFp maxFp capL → ∀ w : writer, oaBPcs (pcOf w)

invariant [B_i0]
  oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → ¬ idxEmpty w ∧ idxOfW w = 0

invariant [B_tab]
  oaRegB tblK minFp maxFp capL → ∀ q ∈ oaRange 1 (tblK), oaTableEmpty q ∨ (oaHist (oaTableVal q) ∧ idxOf tblK minFp maxFp (oaTableVal q) 0 = q)

invariant [B_hist]
  oaRegB tblK minFp maxFp capL → ∀ f ∈ [1,maxFp], oaHist f → ¬ oaTableEmpty (idxOf tblK minFp maxFp f 0) ∧ oaTableVal (idxOf tblK minFp maxFp f 0) = f

invariant [B_mth]
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → ¬ oaTableEmpty (idxOf tblK minFp maxFp (fpOf w) 0) ∧ oaTableVal (idxOf tblK minFp maxFp (fpOf w) 0) = fpOf w

invariant [B_cas]
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcCas → expectedEmpty w

invariant [C_tab]
  oaRegC tblK minFp maxFp capL → ∀ q ∈ oaRange 1 (tblK), oaTableEmpty q ∨ (inFps maxFp) (oaTableVal q) ∨ (inFps maxFp) (-(oaTableVal q))

invariant [C_idx]
  oaRegC tblK minFp maxFp capL → ∀ w : writer, ¬ idxEmpty w

invariant [C_lo]
  oaRegC tblK minFp maxFp capL → ∀ w : writer, loEmpty w ∨ lo w = 0 ∨ (inFps maxFp) (lo w) ∨ (inFps maxFp) (-(lo w))

invariant [C_th]
  oaRegC tblK minFp maxFp capL → ∀ q ∈ oaRange 1 (tblK), ¬ oaTableEmpty q → oaHist (absI (oaTableVal q))

invariant [C_eh]
  oaRegC tblK minFp maxFp capL → ∀ i ∈ oaRange 1 (TLA.TSeq.len external), oaHist (TLA.TSeq.nth external i)

invariant [C_nh]
  oaRegC tblK minFp maxFp capL → ∀ i ∈ oaRange 1 (TLA.TSeq.len newexternal), oaHist (TLA.TSeq.nth newexternal i)

invariant [C_loh]
  oaRegC tblK minFp maxFp capL → ∀ w : writer, loEmpty w ∨ lo w = 0 ∨ oaHist (lo w) ∨ oaHist (-(lo w))

invariant [C_mg]
  oaRegC tblK minFp maxFp capL → ∀ i ∈ oaRange 1 (TLA.TSeq.len external), TLA.TSeq.nth external i ≤ largestElem newexternal → seqContains newexternal (TLA.TSeq.nth external i)

invariant [C_evh]
  oaRegC tblK minFp maxFp capL → (evict ↔ ∃ w : writer, oaHold (pcOf w))

invariant [C_uh]
  oaRegC tblK minFp maxFp capL → ∀ w v : writer, oaHold (pcOf w) → oaHold (pcOf v) → w = v

invariant [C_wc]
  oaRegC tblK minFp maxFp capL → waitCnt = (if oaWait (pcOf (0 : writer)) then 1 else 0) + (if oaWait (pcOf (1 : writer)) then 1 else 0)

invariant [C_mx]
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (oaEvPcs (pcOf e) ∨ pcOf e = PcEndEv) → ∀ w : writer, w ≠ e → oaWait (pcOf w) ∨ pcOf w = PcPut

invariant [C_nx]
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcFlush) → newexternal = TLA.TSeq.empty

ghost relation oaCellEmpty (patch : Bool) (e : writer) (q : Int) :=
  if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else oaTableEmpty q

ghost function oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
  if patch = true ∧ q = modK (ej e + 1) tblK then lo e else oaTableVal q

ghost relation oaTabOK (patch : Bool) (e : writer) :=
  (∀ q ∈ oaRange 1 (tblK), (oaCellEmpty patch e q) ∨ (inFps maxFp) (oaCellVal patch e q) ∨ (inFps maxFp) (-(oaCellVal patch e q))) ∧
  (∀ q ∈ oaRange 1 (tblK), ¬ (oaCellEmpty patch e q) → ∃ k ∈ oaRange 0 (capL - 1), q = (modK k tblK)) ∧
  (∀ j ∈ oaRange 0 (capL - 1), ¬ (oaCellEmpty patch e (modK j tblK)) → ∀ k ∈ oaRange 0 (j - 1), ¬ (oaCellEmpty patch e (modK k tblK))) ∧
  (∀ q ∈ oaRange 1 (tblK), ∀ r ∈ oaRange 1 (tblK), q ≠ r → ¬ (oaCellEmpty patch e q) → ¬ (oaCellEmpty patch e r) → absI (oaCellVal patch e q) ≠ absI (oaCellVal patch e r)) ∧
  (∀ q ∈ oaRange 1 (tblK), ¬ (oaCellEmpty patch e q) → (inFps maxFp) (oaCellVal patch e q) → ¬ seqContains external (oaCellVal patch e q) ∧ ¬ seqContains newexternal (oaCellVal patch e q)) ∧
  (∀ q ∈ oaRange 1 (tblK), ¬ (oaCellEmpty patch e q) → (inFps maxFp) (-(oaCellVal patch e q)) → seqContains external (-(oaCellVal patch e q)) ∨ seqContains newexternal (-(oaCellVal patch e q))) ∧
  (∀ f ∈ [1,maxFp], oaHist f → (∃ q ∈ oaRange 1 tblK, ¬ (oaCellEmpty patch e q) ∧ absI (oaCellVal patch e q) = f) ∨ seqContains external f) ∧
  (∀ q ∈ oaRange 1 (tblK), ¬ (oaCellEmpty patch e q) → oaHist (absI (oaCellVal patch e q)))

invariant [C_e]
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcStrIns → ej e = ei e) ∧ ((pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ((¬ loEmpty e ∧ (inFps maxFp) (lo e)) ∨ ((loEmpty e ∧ oaTableEmpty (modK (ej e + 1) tblK)) ∨ (¬ loEmpty e ∧ ¬ oaTableEmpty (modK (ej e + 1) tblK) ∧ oaTableVal (modK (ej e + 1) tblK) = lo e))) ∧ oaTabOK true e)

invariant [C_t1]
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, oaTabOK false e

ghost relation oaScanOK (w : writer) :=
  ¬ idxEmpty w ∧ 0 ≤ idxOfW w ∧ idxOfW w ≤ capL ∧
  ¬ expectedEmpty w ∧ 0 ≤ expectedOf w ∧ expectedOf w ≤ capL ∧
  (pcOf w = PcOnSnc → expectedOf w ≤ idxOfW w) ∧
  (∀ k ∈ oaRange 0 (idxOfW w - 1), ¬ oaTableEmpty (modK k tblK)) ∧
  (∀ k ∈ oaRange 0 (idxOfW w - 1), k < expectedOf w → (¬ oaTableEmpty (modK k tblK) ∧ (inFps maxFp) (oaTableVal (modK k tblK))) ∧ oaTableVal (modK k tblK) ≠ fpOf w) ∧
  (∀ j ∈ oaRange 0 (capL - 1), (¬ oaTableEmpty (modK j tblK) ∧ oaTableVal (modK j tblK) = fpOf w) →
    (pcOf w = PcCntns ∧ j ≥ idxOfW w) ∨ (j ≥ expectedOf w ∧ ∀ k ∈ oaRange 0 (j - 1), (¬ oaTableEmpty (modK k tblK) ∧ (inFps maxFp) (oaTableVal (modK k tblK)))))

ghost relation oaInsOK (w : writer) :=
  ¬ idxEmpty w ∧ 0 ≤ idxOfW w ∧ idxOfW w ≤ capL ∧
  (∀ k ∈ oaRange 0 (idxOfW w - 1), (¬ oaTableEmpty (modK k tblK) ∧ (inFps maxFp) (oaTableVal (modK k tblK))) ∧ oaTableVal (modK k tblK) ≠ fpOf w) ∧
  (∀ j ∈ oaRange 0 (capL - 1), (¬ oaTableEmpty (modK j tblK) ∧ oaTableVal (modK j tblK) = fpOf w) → ∀ k ∈ oaRange 0 (j - 1), (¬ oaTableEmpty (modK k tblK) ∧ (inFps maxFp) (oaTableVal (modK k tblK)))) ∧
  ¬ seqContains external (fpOf w) ∧
  (pcOf w = PcIsMth → idxOfW w < capL ∧ (¬ oaTableEmpty (modK (idxOfW w) tblK) ∧ (inFps maxFp) (oaTableVal (modK (idxOfW w) tblK)))) ∧
  (pcOf w = PcCas → idxOfW w < capL ∧ (expectedEmpty w ∨ ((inFps maxFp) (-(expectedOf w)) ∧ ¬ (inFps maxFp) (expectedOf w))))

invariant [C_w]
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc → ¬ idxEmpty w ∧ idxOfW w = 0 ∧ ¬ expectedEmpty w ∧ expectedOf w = capL) ∧ ((pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → oaScanOK w) ∧ (oaInsert (pcOf w) → oaInsOK w)
