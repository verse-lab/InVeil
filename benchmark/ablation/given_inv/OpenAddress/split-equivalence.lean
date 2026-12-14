import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was split into. The model's
symbols are left abstract: the equivalences are propositional, so they hold for every model. -/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

variable {writer intSeq pcT : Type} [TLA.TSeq Int intSeq]
variable (PcPick PcPut PcWaitEv PcEndWEv PcChkSnc PcCntns PcOnSnc PcInsrt PcIsMth PcCas PcTryEv
  PcWaitIns PcEndEv PcDone PcStrIns PcNestedIns PcSet PcFlush PcRtrn : pcT)
variable (tblK capL minFp maxFp : Int) (writerIdx : writer → Int) (inFps : Int → Bool)
variable (tableVal : Int → Int) (tableEmpty : Int → Bool) (external newexternal : intSeq) (evict : Bool)
variable (waitCnt : Int) (history : Int → Bool) (pcOf : writer → pcT)
variable (stackFull : writer → Bool) (savedEi savedEj savedLo : writer → Int) (savedLoEmpty : writer → Bool)
variable (ei ej lo : writer → Int) (loEmpty : writer → Bool) (fpOf : writer → Int)
variable (idxOfW : writer → Int) (idxEmpty : writer → Bool) (expectedOf : writer → Int) (expectedEmpty : writer → Bool)
variable (modK : Int → Int → Int) (absI : Int → Int) (idxOf : Int → Int → Int → Int → Int → Int)
variable (largestElem : intSeq → Int) (seqContains : intSeq → Int → Bool)


theorem split_OAC_stack :
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, (stackFull w ↔ oaEvPcs (pcOf w)) ∧ (stackFull w → savedEi w = 1 ∧ savedEj w = 1 ∧ ¬ savedLoEmpty w ∧ savedLo w = 0)) ↔
  ((    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, stackFull w → oaEvPcs (pcOf w)) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, oaEvPcs (pcOf w) → stackFull w) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, stackFull w → savedEi w = 1) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, stackFull w → savedEj w = 1) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, stackFull w → ¬ savedLoEmpty w) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, stackFull w → savedLo w = 0)) := by
  grind

theorem split_OAC_reset :
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, ¬ oaEvPcs (pcOf w) → ei w = 1 ∧ ej w = 1 ∧ ¬ loEmpty w ∧ lo w = 0) ↔
  ((    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, ¬ oaEvPcs (pcOf w) → ei w = 1) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, ¬ oaEvPcs (pcOf w) → ej w = 1) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, ¬ oaEvPcs (pcOf w) → ¬ loEmpty w) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    ∀ w : writer, ¬ oaEvPcs (pcOf w) → lo w = 0)) := by
  grind

theorem split_B_i0 :
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → ¬ idxEmpty w ∧ idxOfW w = 0) ↔
  ((    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → ¬ idxEmpty w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → idxOfW w = 0)) := by
  grind

theorem split_B_hist :
  (    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → ¬ tableEmpty (idxOf tblK minFp maxFp f 0) ∧ tableVal (idxOf tblK minFp maxFp f 0) = f) ↔
  ((    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → ¬ tableEmpty (idxOf tblK minFp maxFp f 0)) ∧
  (    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → tableVal (idxOf tblK minFp maxFp f 0) = f)) := by
  grind

theorem split_B_mth :
  (    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf w) 0) ∧ tableVal (idxOf tblK minFp maxFp (fpOf w) 0) = fpOf w) ↔
  ((    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf w) 0)) ∧
  (    let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
    oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → tableVal (idxOf tblK minFp maxFp (fpOf w) 0) = fpOf w)) := by
  grind

theorem split_C_evh :
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
    oaRegC tblK minFp maxFp capL → (evict ↔ ∃ w : writer, oaHold (pcOf w))) ↔
  ((    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
    oaRegC tblK minFp maxFp capL → evict → ∃ w : writer, oaHold (pcOf w)) ∧
  (    let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
    oaRegC tblK minFp maxFp capL → (∃ w : writer, oaHold (pcOf w)) → evict)) := by
  grind

theorem split_C_e :
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    let oaTabOK (patch : Bool) (e : writer) : Prop :=
      (∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty patch e q) ∨ inFps (oaCellVal patch e q) ∨ inFps (-(oaCellVal patch e q))) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)) ∧
      (∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty patch e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty patch e (modK k tblK))) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty patch e q) → ¬ (oaCellEmpty patch e r) → absI (oaCellVal patch e q) ≠ absI (oaCellVal patch e r)) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → inFps (oaCellVal patch e q) → ¬ seqContains external (oaCellVal patch e q) ∧ ¬ seqContains newexternal (oaCellVal patch e q)) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → inFps (-(oaCellVal patch e q)) → seqContains external (-(oaCellVal patch e q)) ∨ seqContains newexternal (-(oaCellVal patch e q))) ∧
      (∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty patch e q) ∧ absI (oaCellVal patch e q) = f) ∨ seqContains external f) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → history (absI (oaCellVal patch e q)))
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcStrIns → ej e = ei e) ∧ ((pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ((¬ loEmpty e ∧ inFps (lo e)) ∨ ((loEmpty e ∧ tableEmpty (modK (ej e + 1) tblK)) ∨ (¬ loEmpty e ∧ ¬ tableEmpty (modK (ej e + 1) tblK) ∧ tableVal (modK (ej e + 1) tblK) = lo e))) ∧ oaTabOK true e)) ↔
  ((    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, pcOf e = PcStrIns → ej e = ei e) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → (¬ loEmpty e ∧ inFps (lo e)) ∨ ((loEmpty e ∧ tableEmpty (modK (ej e + 1) tblK)) ∨ (¬ loEmpty e ∧ ¬ tableEmpty (modK (ej e + 1) tblK) ∧ tableVal (modK (ej e + 1) tblK) = lo e))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty true e q) ∨ inFps (oaCellVal true e q) ∨ inFps (-(oaCellVal true e q))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty true e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty true e (modK k tblK))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty true e q) → ¬ (oaCellEmpty true e r) → absI (oaCellVal true e q) ≠ absI (oaCellVal true e r)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (oaCellVal true e q) → ¬ seqContains external (oaCellVal true e q)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (oaCellVal true e q) → ¬ seqContains newexternal (oaCellVal true e q)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (-(oaCellVal true e q)) → seqContains external (-(oaCellVal true e q)) ∨ seqContains newexternal (-(oaCellVal true e q))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty true e q) ∧ absI (oaCellVal true e q) = f) ∨ seqContains external f) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → history (absI (oaCellVal true e q)))) := by
  grind

theorem split_C_t1 :
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    let oaTabOK (patch : Bool) (e : writer) : Prop :=
      (∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty patch e q) ∨ inFps (oaCellVal patch e q) ∨ inFps (-(oaCellVal patch e q))) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)) ∧
      (∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty patch e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty patch e (modK k tblK))) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty patch e q) → ¬ (oaCellEmpty patch e r) → absI (oaCellVal patch e q) ≠ absI (oaCellVal patch e r)) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → inFps (oaCellVal patch e q) → ¬ seqContains external (oaCellVal patch e q) ∧ ¬ seqContains newexternal (oaCellVal patch e q)) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → inFps (-(oaCellVal patch e q)) → seqContains external (-(oaCellVal patch e q)) ∨ seqContains newexternal (-(oaCellVal patch e q))) ∧
      (∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty patch e q) ∧ absI (oaCellVal patch e q) = f) ∨ seqContains external f) ∧
      (∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty patch e q) → history (absI (oaCellVal patch e q)))
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, oaTabOK false e) ↔
  ((    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty false e q) ∨ inFps (oaCellVal false e q) ∨ inFps (-(oaCellVal false e q))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty false e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty false e (modK k tblK))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty false e q) → ¬ (oaCellEmpty false e r) → absI (oaCellVal false e q) ≠ absI (oaCellVal false e r)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (oaCellVal false e q) → ¬ seqContains external (oaCellVal false e q)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (oaCellVal false e q) → ¬ seqContains newexternal (oaCellVal false e q)) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (-(oaCellVal false e q)) → seqContains external (-(oaCellVal false e q)) ∨ seqContains newexternal (-(oaCellVal false e q))) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty false e q) ∧ absI (oaCellVal false e q) = f) ∨ seqContains external f) ∧
  (    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
      if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
    let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
      if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
    oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → history (absI (oaCellVal false e q)))) := by
  grind

theorem split_C_w :
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    let oaScanOK (w : writer) : Prop :=
      ¬ idxEmpty w ∧ 0 ≤ idxOfW w ∧ idxOfW w ≤ capL ∧
    ¬ expectedEmpty w ∧ 0 ≤ expectedOf w ∧ expectedOf w ≤ capL ∧
      (pcOf w = PcOnSnc → expectedOf w ≤ idxOfW w) ∧
      (∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)) ∧
      (∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK))) ∧ tableVal (modK k tblK) ≠ fpOf w) ∧
      (∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) →
      (pcOf w = PcCntns ∧ j ≥ idxOfW w) ∨ (j ≥ expectedOf w ∧ ∀ k : Int, 0 ≤ k → k < j → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK)))))
    let oaInsOK (w : writer) : Prop :=
      ¬ idxEmpty w ∧ 0 ≤ idxOfW w ∧ idxOfW w ≤ capL ∧
      (∀ k : Int, 0 ≤ k → k < idxOfW w → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK))) ∧ tableVal (modK k tblK) ≠ fpOf w) ∧
      (∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK)))) ∧
    ¬ seqContains external (fpOf w) ∧
      (pcOf w = PcIsMth → idxOfW w < capL ∧ (¬ tableEmpty (modK (idxOfW w) tblK) ∧ inFps (tableVal (modK (idxOfW w) tblK)))) ∧
      (pcOf w = PcCas → idxOfW w < capL ∧ (expectedEmpty w ∨ (inFps (-(expectedOf w)) ∧ ¬ inFps (expectedOf w))))
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc → ¬ idxEmpty w ∧ idxOfW w = 0 ∧ ¬ expectedEmpty w ∧ expectedOf w = capL) ∧ ((pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → oaScanOK w) ∧ (oaInsert (pcOf w) → oaInsOK w)) ↔
  ((    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → ¬ idxEmpty w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → idxOfW w = 0) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → ¬ expectedEmpty w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → expectedOf w = capL) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ idxEmpty w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ idxOfW w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → idxOfW w ≤ capL) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ expectedEmpty w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ expectedOf w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → expectedOf w ≤ capL) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → pcOf w = PcOnSnc → expectedOf w ≤ idxOfW w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → ¬ tableEmpty (modK k tblK)) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → inFps (tableVal (modK k tblK))) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → tableVal (modK k tblK) ≠ fpOf w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → (pcOf w = PcCntns ∧ j ≥ idxOfW w) ∨ (j ≥ expectedOf w ∧ ∀ k : Int, 0 ≤ k → k < j → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK))))) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ¬ idxEmpty w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → 0 ≤ idxOfW w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → idxOfW w ≤ capL) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → inFps (tableVal (modK k tblK))) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → tableVal (modK k tblK) ≠ fpOf w) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → ¬ tableEmpty (modK k tblK)) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → inFps (tableVal (modK k tblK))) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ¬ seqContains external (fpOf w)) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → idxOfW w < capL) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → ¬ tableEmpty (modK (idxOfW w) tblK)) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → inFps (tableVal (modK (idxOfW w) tblK))) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcCas → idxOfW w < capL) ∧
  (    let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
    let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
    oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcCas → expectedEmpty w ∨ (inFps (-(expectedOf w)) ∧ ¬ inFps (expectedOf w)))) := by
  grind
