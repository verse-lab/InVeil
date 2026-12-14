invariant [OAT_hist]
  ∀ f : Int, history f → inFps f

invariant [OAT_fp]
  ∀ w : writer, inFps (fpOf w) ∨ fpOf w = 0

invariant [OAC_fp]
  ∀ w : writer, pcOf w ≠ PcPick → pcOf w ≠ PcDone → inFps (fpOf w)

invariant [OAC_done]
  ∀ w : writer, pcOf w = PcDone → ∀ f : Int, inFps f → history f

-- OAC_stack, split: each clause below is one conjunct of the source clause.
invariant [OAC_stack_pc]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → oaEvPcs (pcOf w)

invariant [OAC_stack_full]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, oaEvPcs (pcOf w) → stackFull w

invariant [OAC_stack_ei]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → savedEi w = 1

invariant [OAC_stack_ej]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → savedEj w = 1

invariant [OAC_stack_lo_set]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → ¬ savedLoEmpty w

invariant [OAC_stack_lo]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → savedLo w = 0

-- OAC_reset, split: each clause below is one conjunct of the source clause.
invariant [OAC_reset_ei]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ei w = 1

invariant [OAC_reset_ej]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ej w = 1

invariant [OAC_reset_lo_set]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ¬ loEmpty w

invariant [OAC_reset_lo]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → lo w = 0

invariant [OAS_ext]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len external → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len external → i < j → TSeq.nth external i < TSeq.nth external j

invariant [OAS_nx]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len newexternal → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len newexternal → i < j → TSeq.nth newexternal i < TSeq.nth newexternal j

invariant [B_ev]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → evict = false

invariant [B_ext]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → external = TSeq.empty

invariant [B_nx]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → newexternal = TSeq.empty

invariant [B_wc]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → waitCnt = 0

invariant [B_idx]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, ¬ idxEmpty w

invariant [B_pc]
  let oaBPcs (p : pcT) : Prop := p = PcPick ∨ p = PcPut ∨ p = PcChkSnc ∨ p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas ∨ p = PcDone
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, oaBPcs (pcOf w)

-- B_i0, split: each clause below is one conjunct of the source clause.
invariant [B_i0_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → ¬ idxEmpty w

invariant [B_i0_zero]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → idxOfW w = 0

invariant [B_tab]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ q : Int, 1 ≤ q → q ≤ tblK → tableEmpty q ∨ (history (tableVal q) ∧ idxOf tblK minFp maxFp (tableVal q) 0 = q)

-- B_hist, split: each clause below is one conjunct of the source clause.
invariant [B_hist_set]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → ¬ tableEmpty (idxOf tblK minFp maxFp f 0)

invariant [B_hist_val]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → tableVal (idxOf tblK minFp maxFp f 0) = f

-- B_mth, split: each clause below is one conjunct of the source clause.
invariant [B_mth_set]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf w) 0)

invariant [B_mth_val]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → tableVal (idxOf tblK minFp maxFp (fpOf w) 0) = fpOf w

invariant [B_cas]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcCas → expectedEmpty w

invariant [C_tab]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ q : Int, 1 ≤ q → q ≤ tblK → tableEmpty q ∨ inFps (tableVal q) ∨ inFps (-(tableVal q))

invariant [C_idx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, ¬ idxEmpty w

invariant [C_lo]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, loEmpty w ∨ lo w = 0 ∨ inFps (lo w) ∨ inFps (-(lo w))

invariant [C_th]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ tableEmpty q → history (absI (tableVal q))

invariant [C_eh]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len external → history (TSeq.nth external i)

invariant [C_nh]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len newexternal → history (TSeq.nth newexternal i)

invariant [C_loh]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, loEmpty w ∨ lo w = 0 ∨ history (lo w) ∨ history (-(lo w))

invariant [C_mg]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len external → TSeq.nth external i ≤ largestElem newexternal → seqContains newexternal (TSeq.nth external i)

-- C_evh, split: each clause below is one conjunct of the source clause.
invariant [C_evh_holder]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
  oaRegC tblK minFp maxFp capL → evict → ∃ w : writer, oaHold (pcOf w)

invariant [C_evh_evict]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
  oaRegC tblK minFp maxFp capL → (∃ w : writer, oaHold (pcOf w)) → evict

invariant [C_uh]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
  oaRegC tblK minFp maxFp capL → ∀ w v : writer, oaHold (pcOf w) → oaHold (pcOf v) → w = v

invariant [C_wc]
  let oaWait (p : pcT) : Prop := p = PcWaitEv ∨ p = PcEndWEv
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ s : Finset Nat, (∀ k : Nat, TLA.FinSet.mem k s = true ↔ ∃ w : writer, writerIdx w = (k : Int) ∧ oaWait (pcOf w)) → waitCnt = TLA.FinSet.card s

invariant [C_mx]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaWait (p : pcT) : Prop := p = PcWaitEv ∨ p = PcEndWEv
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (oaEvPcs (pcOf e) ∨ pcOf e = PcEndEv) → ∀ w : writer, w ≠ e → oaWait (pcOf w) ∨ pcOf w = PcPut

invariant [C_nx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcFlush) → newexternal = TSeq.empty

-- C_e, split: each clause below is one conjunct of the source clause.
invariant [C_e_strins]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, pcOf e = PcStrIns → ej e = ei e

invariant [C_e_lo]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → (¬ loEmpty e ∧ inFps (lo e)) ∨ ((loEmpty e ∧ tableEmpty (modK (ej e + 1) tblK)) ∨ (¬ loEmpty e ∧ ¬ tableEmpty (modK (ej e + 1) tblK) ∧ tableVal (modK (ej e + 1) tblK) = lo e))

invariant [C_e_tab_val]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty true e q) ∨ inFps (oaCellVal true e q) ∨ inFps (-(oaCellVal true e q))

invariant [C_e_tab_probe]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)

invariant [C_e_tab_prefix]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty true e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty true e (modK k tblK))

invariant [C_e_tab_distinct]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty true e q) → ¬ (oaCellEmpty true e r) → absI (oaCellVal true e q) ≠ absI (oaCellVal true e r)

invariant [C_e_tab_pos_ext]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (oaCellVal true e q) → ¬ seqContains external (oaCellVal true e q)

invariant [C_e_tab_pos_nx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (oaCellVal true e q) → ¬ seqContains newexternal (oaCellVal true e q)

invariant [C_e_tab_neg]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (-(oaCellVal true e q)) → seqContains external (-(oaCellVal true e q)) ∨ seqContains newexternal (-(oaCellVal true e q))

invariant [C_e_tab_hist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty true e q) ∧ absI (oaCellVal true e q) = f) ∨ seqContains external f

invariant [C_e_tab_inhist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → history (absI (oaCellVal true e q))

-- C_t1, split: each clause below is one conjunct of the source clause.
invariant [C_t1_val]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty false e q) ∨ inFps (oaCellVal false e q) ∨ inFps (-(oaCellVal false e q))

invariant [C_t1_probe]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)

invariant [C_t1_prefix]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty false e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty false e (modK k tblK))

invariant [C_t1_distinct]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty false e q) → ¬ (oaCellEmpty false e r) → absI (oaCellVal false e q) ≠ absI (oaCellVal false e r)

invariant [C_t1_pos_ext]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (oaCellVal false e q) → ¬ seqContains external (oaCellVal false e q)

invariant [C_t1_pos_nx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (oaCellVal false e q) → ¬ seqContains newexternal (oaCellVal false e q)

invariant [C_t1_neg]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (-(oaCellVal false e q)) → seqContains external (-(oaCellVal false e q)) ∨ seqContains newexternal (-(oaCellVal false e q))

invariant [C_t1_hist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty false e q) ∧ absI (oaCellVal false e q) = f) ∨ seqContains external f

invariant [C_t1_inhist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → history (absI (oaCellVal false e q))

-- C_w, split: each clause below is one conjunct of the source clause.
invariant [C_w_chk_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → ¬ idxEmpty w

invariant [C_w_chk_idx]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → idxOfW w = 0

invariant [C_w_chk_exp_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → ¬ expectedEmpty w

invariant [C_w_chk_exp]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → expectedOf w = capL

invariant [C_w_scan_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ idxEmpty w

invariant [C_w_scan_idx_lo]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ idxOfW w

invariant [C_w_scan_idx_hi]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → idxOfW w ≤ capL

invariant [C_w_scan_exp_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ expectedEmpty w

invariant [C_w_scan_exp_lo]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ expectedOf w

invariant [C_w_scan_exp_hi]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → expectedOf w ≤ capL

invariant [C_w_scan_onsnc]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → pcOf w = PcOnSnc → expectedOf w ≤ idxOfW w

invariant [C_w_scan_prefix]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)

invariant [C_w_scan_seen_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → ¬ tableEmpty (modK k tblK)

invariant [C_w_scan_seen_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → inFps (tableVal (modK k tblK))

invariant [C_w_scan_seen_ne]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → tableVal (modK k tblK) ≠ fpOf w

invariant [C_w_scan_fp]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → (pcOf w = PcCntns ∧ j ≥ idxOfW w) ∨ (j ≥ expectedOf w ∧ ∀ k : Int, 0 ≤ k → k < j → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK))))

invariant [C_w_ins_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ¬ idxEmpty w

invariant [C_w_ins_idx_lo]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → 0 ≤ idxOfW w

invariant [C_w_ins_idx_hi]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → idxOfW w ≤ capL

invariant [C_w_ins_prefix_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)

invariant [C_w_ins_prefix_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → inFps (tableVal (modK k tblK))

invariant [C_w_ins_prefix_ne]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → tableVal (modK k tblK) ≠ fpOf w

invariant [C_w_ins_fp_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → ¬ tableEmpty (modK k tblK)

invariant [C_w_ins_fp_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → inFps (tableVal (modK k tblK))

invariant [C_w_ins_ext]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ¬ seqContains external (fpOf w)

invariant [C_w_ins_ismth_idx]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → idxOfW w < capL

invariant [C_w_ins_ismth_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → ¬ tableEmpty (modK (idxOfW w) tblK)

invariant [C_w_ins_ismth_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → inFps (tableVal (modK (idxOfW w) tblK))

invariant [C_w_ins_cas_idx]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcCas → idxOfW w < capL

invariant [C_w_ins_cas_exp]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcCas → expectedEmpty w ∨ (inFps (-(expectedOf w)) ∧ ¬ inFps (expectedOf w))
