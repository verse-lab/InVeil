import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«byzantine-paxos-bpconproof-chain».Original
import VeilRefinement.Frontend
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

/-!
# ByzpaxosBPConProof refines PConAbstract

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! PConProof.tla as instantiated by BPConProof.
Messages are split by tag, and the real-acceptor predicate represents the
source Acceptor subset of the shared concrete carrier. -/
veil module PConAbstract

type value
type acceptor
type ballot
type quorum

immutable relation isValue : value → Bool
immutable relation isAcceptor : acceptor → Bool
immutable relation member : acceptor → quorum → Bool
immutable function ballotNumber : ballot → Nat
immutable function previousNumber : Option ballot → Int

function maxBal : acceptor → Int
function maxVBal : acceptor → Option ballot
function maxVVal : acceptor → Option value
relation sent1a : ballot → Bool
relation sent1b : acceptor → ballot → Option ballot → Option value → Bool
relation sent1c : ballot → value → Bool
relation sent2a : ballot → value → Bool
relation sent2b : acceptor → ballot → value → Bool

#gen_state

-- QA for the quorum family obtained by intersecting ByzQuorum with Acceptor.
assumption [QA_subset] ∀ a q, member a q → isAcceptor a
assumption [QA_intersect] ∀ q r, ∃ a, member a q ∧ member a r
assumption [previousNone] previousNumber none = -1
assumption [previousSome] ∀ b : ballot, previousNumber (some b) = (ballotNumber b : Int)

ghost relation showsSafeAt (q : quorum) (b : ballot) (v : value) :=
  (∀ a, member a q → ∃ mb mv, sent1b a b mb mv) ∧
  ((∀ a mb mv, member a q → sent1b a b mb mv → previousNumber mb = -1) ∨
    (∃ k : ballot, sent1c k v ∧
      ∀ a mb mv, member a q → sent1b a b mb mv →
        previousNumber mb ≤ (ballotNumber k : Int) ∧
        (previousNumber mb = (ballotNumber k : Int) → mv = some v)))

after_init {
  maxBal A := (-1 : Int)
  maxVBal A := none
  maxVVal A := none
  sent1a B := false
  sent1b A B MB MV := false
  sent1c B V := false
  sent2a B V := false
  sent2b A B V := false
}

action Phase1b (self : acceptor) (b : ballot) {
  require isAcceptor self
  require (ballotNumber b : Int) > maxBal self ∧ sent1a b
  maxBal self := (ballotNumber b : Int)
  sent1b self b (maxVBal self) (maxVVal self) := true
}

action Phase2b (self : acceptor) (b : ballot) {
  require isAcceptor self
  require (ballotNumber b : Int) ≥ maxBal self
  let v : value :| sent2a b v
  maxBal self := (ballotNumber b : Int)
  maxVBal self := some b
  maxVVal self := some v
  sent2b self b v := true
}

action Leader1a (b : ballot) {
  sent1a b := true
}

action Leader1c (b : ballot) {
  let selected : value → Bool :| ∀ v, selected v → isValue v ∧ ∃ q, showsSafeAt q b v
  sent1c b V := sent1c b V || selected V
}

action Leader2a (b : ballot) (v : value) {
  require isValue v
  require ∀ w, ¬ sent2a b w
  require sent1c b v
  sent2a b v := true
}

set_option synthInstance.maxHeartbeats 0
#gen_spec
#register_module

end PConAbstract

/-! ## Refinement map -/

-- The refinement substitutes PmaxBal and the five-tag msgs view.
refinement_map PConRefinement {
  sorts value := value
        acceptor := bacc
        ballot := ballot
        quorum := bquorum
  theory_map th => {
    isValue := th.isValue
    isAcceptor := th.isAcc
    member := fun a q => th.isAcc a && th.bqMember a q
    ballotNumber := th.ballotNumber
    previousNumber := th.previousNumber
  }
  state_map c => {
    -- For real acceptors every 1b/2b send sets the concrete maxBal to
    -- its ballot, and the three real-acceptor sends never decrease maxBal.
    -- It is therefore an upper bound for the scan, not the projected promise.
    maxBal := fun a => if th.isAcc a then
      (List.range (c.maxBal a + 1).toNat).foldl (fun best n =>
        if (∃ b, th.ballotNumber b = n ∧
            ((∃ mb mv hist, c.sent1b a b mb mv hist = true) ∨
              ∃ v, c.sent2b a b v = true))
        then (n : Int) else best) (-1 : Int)
      else -1
    maxVBal := fun a => if th.isAcc a then c.maxVBal a else none
    maxVVal := fun a => if th.isAcc a then c.maxVVal a else none
    sent1a := c.sent1a
    sent1b := fun a b mb mv => th.isAcc a && decide (∃ hist, c.sent1b a b mb mv hist = true)
    sent1c := fun b v => c.sent1c b v && decide
      (∃ a, th.isAcc a = true ∧
        pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber c.knowsSent a b v)
    sent2a := fun b v => th.isValue v && decide
      (∃ q, ∀ a, th.isAcc a = true → th.bqMember a q = true → c.sent2av a b v = true)
    sent2b := fun a b v => th.isAcc a && c.sent2b a b v
  }
}

#refinement_goal PConRefinement : ByzpaxosBPConProof => PConAbstract

/-! ## Forward simulation -/

open ByzpaxosBPConProof

theorem PConRefinement.forwardSimulation : PConRefinement.ProofObligation := by
  intro hInv
  classical
  unfold PConRefinement.Obligation
  intro value bacc ballot bquorum wquorum vbset _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro th hass
    dsimp only [PConAbstract.relationalTransitionSystem, ByzpaxosBPConProof.relationalTransitionSystem] at hass ⊢
    simp only [ByzpaxosBPConProof.Assumptions, getFrom, readFrom, id, nextSimp] at hass
    obtain ⟨_, _, _, _, hpn, hps, hbqa, -⟩ := hass
    simp only [PConAbstract.Assumptions, PConRefinement.theoryMap, PConAbstract.QA_subset, PConAbstract.QA_intersect,
      PConAbstract.previousNone, PConAbstract.previousSome, getFrom, readFrom, id, nextSimp]
    refine ⟨fun a q h => h.1, fun q r => ?_, hpn, hps⟩
    obtain ⟨a, ha, h1, h2⟩ := hbqa q r
    exact ⟨a, ⟨ha, h1⟩, ha, h2⟩
  · intro th s hass hinit
    dsimp only [PConAbstract.relationalTransitionSystem, ByzpaxosBPConProof.relationalTransitionSystem] at hass hinit ⊢
    simp only [ByzpaxosBPConProof.Assumptions, getFrom, readFrom, id, nextSimp] at hass
    obtain ⟨_, _, _, _, _, _, hbqa, -⟩ := hass
    simp only [nextSimp, substateSimp] at hinit ⊢
    obtain ⟨e, he, rfl⟩ := hinit
    dsimp only [setIn, instIsSubStateOfRefl, PConRefinement.stateMap, PConRefinement.theoryMap]
    congr 1
    all_goals (repeat (apply funext; intro))
    all_goals (try simp)
    intro _ q
    obtain ⟨a, ha, h1, -⟩ := hbqa q q
    exact ⟨a, ha, h1⟩
  · intro th s lbl post hass hr hs
    have hr' : (ByzpaxosBPConProof.relationalTransitionSystem value bacc ballot bquorum wquorum vbset).reachable th post :=
      .step s post hr ⟨lbl, hs⟩
    have hValid := hInv value bacc ballot bquorum wquorum vbset th s hr
    have hValid' := hInv value bacc ballot bquorum wquorum vbset th post hr'
    clear hInv hr hr'
    simp only [ByzpaxosBPConProof.Invariants] at hValid hValid'
    obtain ⟨_, h_type_maxBal, h_type_maxVVal, h_type_knowsSent, h_type_1b, h_type_1c, h_type_2av, h_type_2b,
      _, _, h_inv_1b1, h_inv_1b2, h_maxBal_1b, h_maxBal_2av, h_maxBal_2b, h_inv_2av1, h_inv_2av2, h_inv_2av3,
      h_accInv, h_knowsSentInv⟩ := hValid
    obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_inv_2av1', -⟩ := hValid'
    simp only [ByzpaxosBPConProof.type_maxBal, ByzpaxosBPConProof.type_1c,
      ByzpaxosBPConProof.maxBal_1b, ByzpaxosBPConProof.maxBal_2b,
      ByzpaxosBPConProof.inv_1b1, ByzpaxosBPConProof.inv_1b2,
      ByzpaxosBPConProof.inv_2av1, ByzpaxosBPConProof.inv_2av2,
      ByzpaxosBPConProof.knowsSentInv, ByzpaxosBPConProof.in1cMsgs,
      ByzpaxosBPConProof.knowsSafeAt, getFrom, readFrom, id, nextSimp] at h_type_maxBal h_type_1c h_maxBal_1b h_maxBal_2b h_inv_1b1 h_inv_1b2 h_inv_2av1 h_inv_2av2 h_knowsSentInv h_inv_2av1'
    clear h_type_maxVVal h_type_knowsSent h_type_1b h_type_2av h_type_2b h_maxBal_2av h_inv_2av3 h_accInv
    dsimp only [ByzpaxosBPConProof.relationalTransitionSystem] at hs hass
    simp only [ByzpaxosBPConProof.Assumptions, getFrom, readFrom, id, nextSimp] at hass
    obtain ⟨-, -, -, -, hpn, hps, hbqa, hweak, -⟩ := hass
    cases lbl
    case Phase1b self =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hacc, b, hgt, h1a, rfl⟩ := hs
      left
      refine ⟨.Phase1b self b, ?_⟩
      dsimp only [PConAbstract.relationalTransitionSystem]
      veil_dsimp only [PConAbstract.Next, PConAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      refine ⟨hacc, ?_, h1a, ?_⟩
      · rw [if_pos hacc]
        have h1 := h_type_maxBal self hacc
        refine lt_of_le_of_lt (le_trans (scan_le _) ?_) hgt
        omega
      · congr 1
        · funext x
          by_cases hx : self = x
          · subst hx
            simp only [if_true, hacc]
            have hk : ((th.ballotNumber b : Int) + 1).toNat = th.ballotNumber b + 1 := by omega
            rw [hk]
            exact (scan_top _ ⟨b, rfl, Or.inl ⟨s.maxVBal self, s.maxVVal self, s.twoAvSent self, by simp⟩⟩).symm
          · simp only [hx, if_false, false_and]
        · funext a b' mb mv
          simp only [hacc, if_true]
          by_cases h : self = a ∧ b = b' ∧ s.maxVBal self = mb ∧ s.maxVVal self = mv
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            simp [hacc]
          · rw [if_neg h]
            have hn : ∀ hist, ¬(self = a ∧ b = b' ∧ s.maxVBal self = mb ∧ s.maxVVal self = mv ∧ s.twoAvSent self = hist) :=
              fun hist h' => h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
            simp only [hn, if_false]
    case Phase2b self v =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hv, hacc, b, hle, ⟨q, hq⟩, rfl⟩ := hs
      left
      refine ⟨.Phase2b self b, ?_⟩
      dsimp only [PConAbstract.relationalTransitionSystem]
      veil_dsimp only [PConAbstract.Next, PConAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      refine ⟨hacc, ?_, v, ?_, ?_⟩
      · rw [if_pos hacc]
        have h1 := h_type_maxBal self hacc
        refine le_trans (scan_le _) ?_
        omega
      · simp only [hv, Bool.true_and, decide_eq_true_eq]
        exact ⟨q, fun a _ hqa => hq a hqa⟩
      · congr 1
        · funext x
          by_cases hx : self = x
          · subst hx
            simp only [if_true, hacc]
            have hk : ((th.ballotNumber b : Int) + 1).toNat = th.ballotNumber b + 1 := by omega
            rw [hk]
            exact (scan_top _ ⟨b, rfl, Or.inr ⟨v, by simp⟩⟩).symm
          · simp only [hx, if_false, false_and]
        · funext x
          by_cases hx : self = x
          · subst hx; simp [hacc]
          · simp [hx]
        · funext x
          by_cases hx : self = x
          · subst hx; simp [hacc]
          · simp [hx]
        · funext a b' v'
          by_cases h : self = a ∧ b = b' ∧ v = v'
          · obtain ⟨rfl, rfl, rfl⟩ := h; simp [hacc]
          · simp [h]
    case Leader1a =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨b, rfl⟩ := hs
      left
      refine ⟨.Leader1a b, ?_⟩
      dsimp only [PConAbstract.relationalTransitionSystem]
      veil_dsimp only [PConAbstract.Next, PConAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
    case LearnKnowsSent self =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨S, hacc, b, hS, rfl⟩ := hs
      left
      refine ⟨.Leader1c b, ?_⟩
      dsimp only [PConAbstract.relationalTransitionSystem]
      veil_dsimp only [PConAbstract.Next, PConAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      have hmono : ∀ a x V0, pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber s.knowsSent a x V0 →
          pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber
            (fun x x_1 x_2 x_3 x_4 x_5 => if self = x ∧ b = x_2 then s.knowsSent self x_1 b x_3 x_4 x_5 || S x_1 x_3 x_4 x_5
              else s.knowsSent x x_1 x_2 x_3 x_4 x_5) a x V0 := by
        intro a x V0 hk
        refine pconKnowsSafeAt_mono _ _ _ _ _ _ _ a x _ ?_ hk
        intro y mb mv t h
        by_cases hc : self = a ∧ b = x
        · obtain ⟨rfl, rfl⟩ := hc; simp [h]
        · simp [hc, h]
      have hmono' : ∀ a x V0, b ≠ x → pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber
            (fun x x_1 x_2 x_3 x_4 x_5 => if self = x ∧ b = x_2 then s.knowsSent self x_1 b x_3 x_4 x_5 || S x_1 x_3 x_4 x_5
              else s.knowsSent x x_1 x_2 x_3 x_4 x_5) a x V0 →
          pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber s.knowsSent a x V0 := by
        intro a x V0 hbx hk
        refine pconKnowsSafeAt_mono _ _ _ _ _ _ _ a x _ ?_ hk
        intro y mb mv t h
        simpa [hbx] using h
      refine ⟨fun v => s.sent1c b v && decide (∃ a, th.isAcc a = true ∧
          pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber
            (fun x x_1 x_2 x_3 x_4 x_5 => if self = x ∧ b = x_2 then s.knowsSent self x_1 b x_3 x_4 x_5 || S x_1 x_3 x_4 x_5
              else s.knowsSent x x_1 x_2 x_3 x_4 x_5) a b v), ?_, ?_⟩
      · intro v hsel
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsel
        obtain ⟨h1c, ac, hac, hks⟩ := hsel
        refine ⟨h_type_1c b v h1c, ?_⟩
        have hks1 : ∀ x mb mv s', (fun x x_1 x_2 x_3 x_4 x_5 => if self = x ∧ b = x_2 then s.knowsSent self x_1 b x_3 x_4 x_5 || S x_1 x_3 x_4 x_5
              else s.knowsSent x x_1 x_2 x_3 x_4 x_5) ac x b mb mv s' = true → s.sent1b x b mb mv s' = true := by
          intro x mb mv s' h
          by_cases hc : self = ac
          · subst hc
            simp only [true_and, if_true, Bool.or_eq_true] at h
            rcases h with h | h
            · exact h_knowsSentInv self hacc x b mb mv s' h
            · exact hS x mb mv s' h
          · simp only [hc, false_and, if_false] at h
            exact h_knowsSentInv ac hac x b mb mv s' h
        have h1b1 : ∀ x mb mv s', s.sent1b x b mb mv s' = true → th.isAcc x = true → ∀ w n, th.vbMem s' w n = true →
            (s.sent1c n w && decide (∃ a, th.isAcc a = true ∧ pconKnowsSafeAt th.bqMember th.wqMember
              th.vbMem th.ballotNumber th.previousNumber s.knowsSent a n w)) = true := by
          intro x mb mv s' h hx w n hn
          obtain ⟨h1, a, ha, hk⟩ := h_inv_1b1 x b mb mv s' h hx w n hn
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h1, a, ha, hk⟩
        have h1b2 : ∀ x mb1 mv1 s1 mb2 mv2 s2, s.sent1b x b mb1 mv1 s1 = true → s.sent1b x b mb2 mv2 s2 = true →
            th.isAcc x = true → mb1 = mb2 ∧ mv1 = mv2 := by
          intro x mb1 mv1 s1 mb2 mv2 s2 h1 h2 hx
          obtain ⟨e1, e2, -⟩ := h_inv_1b2 x b mb1 mv1 s1 mb2 mv2 s2 h1 h2 hx
          exact ⟨e1, e2⟩
        obtain ⟨q, hq1, hq2⟩ := knowsSafeAt_shows th.isAcc th.bqMember th.wqMember th.vbMem th.ballotNumber
          th.previousNumber _ s.sent1b
          (fun n w => (s.sent1c n w && decide (∃ a, th.isAcc a = true ∧ pconKnowsSafeAt th.bqMember th.wqMember
            th.vbMem th.ballotNumber th.previousNumber s.knowsSent a n w)) = true)
          ac b v hweak hks1 h1b1 h1b2 hks
        refine ⟨q, ?_, ?_⟩
        · intro a ha
          simp only [Bool.and_eq_true] at ha
          obtain ⟨mb, mv, s', hs'⟩ := hq1 a ha.1 ha.2
          exact ⟨mb, mv, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ha.1, s', hs'⟩⟩
        · rcases hq2 with hq2 | ⟨k, hk, hq2⟩
          · left
            intro a mb mv ha hsb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hsb
            obtain ⟨s', hs'⟩ := hsb.2
            exact hq2 a mb mv s' ha.1 ha.2 hs'
          · right
            refine ⟨k, hk, ?_⟩
            intro a mb mv ha hsb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hsb
            obtain ⟨s', hs'⟩ := hsb.2
            exact hq2 a mb mv s' ha.1 ha.2 hs'
      · congr 1
        funext x V
        by_cases hx : b = x
        · subst hx
          simp only [if_true]
          cases h1c : s.sent1c b V
          · simp
          · simp only [Bool.true_and]
            rw [Bool.eq_iff_iff]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨a, ha, hk⟩ | h)
              · exact ⟨a, ha, hmono a b V hk⟩
              · exact h
            · intro h; exact Or.inr h
        · simp only [hx, if_false]
          congr 1
          simp only [decide_eq_decide]
          constructor
          · rintro ⟨a, ha, hk⟩; exact ⟨a, ha, hmono a x V hk⟩
          · rintro ⟨a, ha, hk⟩; exact ⟨a, ha, hmono' a x V hx hk⟩
    case Leader1c =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨S, b, hS, rfl⟩ := hs
      left
      refine ⟨.Leader1c b, ?_⟩
      dsimp only [PConAbstract.relationalTransitionSystem]
      veil_dsimp only [PConAbstract.Next, PConAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      refine ⟨fun v => (s.sent1c b v || S v) && decide (∃ a, th.isAcc a = true ∧
          pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber s.knowsSent a b v), ?_, ?_⟩
      · intro v hsel
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsel
        obtain ⟨h1c, ac, hac, hks⟩ := hsel
        refine ⟨?_, ?_⟩
        · rcases h1c with h | h
          · exact h_type_1c b v h
          · exact hS v h
        have hks1 : ∀ x mb mv s', s.knowsSent ac x b mb mv s' = true → s.sent1b x b mb mv s' = true :=
          fun x mb mv s' h => h_knowsSentInv ac hac x b mb mv s' h
        have h1b1 : ∀ x mb mv s', s.sent1b x b mb mv s' = true → th.isAcc x = true → ∀ w n, th.vbMem s' w n = true →
            (s.sent1c n w && decide (∃ a, th.isAcc a = true ∧ pconKnowsSafeAt th.bqMember th.wqMember
              th.vbMem th.ballotNumber th.previousNumber s.knowsSent a n w)) = true := by
          intro x mb mv s' h hx w n hn
          obtain ⟨h1, a, ha, hk⟩ := h_inv_1b1 x b mb mv s' h hx w n hn
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h1, a, ha, hk⟩
        have h1b2 : ∀ x mb1 mv1 s1 mb2 mv2 s2, s.sent1b x b mb1 mv1 s1 = true → s.sent1b x b mb2 mv2 s2 = true →
            th.isAcc x = true → mb1 = mb2 ∧ mv1 = mv2 := by
          intro x mb1 mv1 s1 mb2 mv2 s2 h1 h2 hx
          obtain ⟨e1, e2, -⟩ := h_inv_1b2 x b mb1 mv1 s1 mb2 mv2 s2 h1 h2 hx
          exact ⟨e1, e2⟩
        obtain ⟨q, hq1, hq2⟩ := knowsSafeAt_shows th.isAcc th.bqMember th.wqMember th.vbMem th.ballotNumber
          th.previousNumber s.knowsSent s.sent1b
          (fun n w => (s.sent1c n w && decide (∃ a, th.isAcc a = true ∧ pconKnowsSafeAt th.bqMember th.wqMember
            th.vbMem th.ballotNumber th.previousNumber s.knowsSent a n w)) = true)
          ac b v hweak hks1 h1b1 h1b2 hks
        refine ⟨q, ?_, ?_⟩
        · intro a ha
          simp only [Bool.and_eq_true] at ha
          obtain ⟨mb, mv, s', hs'⟩ := hq1 a ha.1 ha.2
          exact ⟨mb, mv, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ha.1, s', hs'⟩⟩
        · rcases hq2 with hq2 | ⟨k, hk, hq2⟩
          · left
            intro a mb mv ha hsb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hsb
            obtain ⟨s', hs'⟩ := hsb.2
            exact hq2 a mb mv s' ha.1 ha.2 hs'
          · right
            refine ⟨k, hk, ?_⟩
            intro a mb mv ha hsb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hsb
            obtain ⟨s', hs'⟩ := hsb.2
            exact hq2 a mb mv s' ha.1 ha.2 hs'
      · congr 1
        funext x V
        by_cases hx : b = x
        · subst hx
          simp only [if_true]
          cases h1 : s.sent1c b V <;> cases h2 : S V <;> simp
        · simp only [hx, if_false]
    case Fake1b self s0 =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hna, b, mv, hmv, mb, rfl⟩ := hs
      right
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      congr 1
      · funext a
        by_cases ha : th.isAcc a = true
        · have hne : ¬self = a := fun h => hna (h ▸ ha)
          simp only [hne, false_and, if_false]
        · simp [ha]
      · funext a b' mb' mv'
        by_cases ha : th.isAcc a = true
        · have hne : ¬self = a := fun h => hna (h ▸ ha)
          simp only [hne, false_and, if_false]
        · simp [ha]
    case Fake2av self v =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hv, hna, b, rfl⟩ := hs
      right
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      congr 1
      funext b' w
      congr 1
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q, fun a ha hqa => ?_⟩
        have hne : ¬self = a := fun h => hna (h ▸ ha)
        simp only [hne, false_and, if_false]
        exact hq a ha hqa
      · rintro ⟨q, hq⟩
        refine ⟨q, fun a ha hqa => ?_⟩
        have hne : ¬self = a := fun h => hna (h ▸ ha)
        have := hq a ha hqa
        simp only [hne, false_and, if_false] at this
        exact this
    case Fake2b self v =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hv, hna, b, rfl⟩ := hs
      right
      dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
      congr 1
      · funext a
        by_cases ha : th.isAcc a = true
        · have hne : ¬self = a := fun h => hna (h ▸ ha)
          simp only [hne, false_and, if_false]
        · simp [ha]
      · funext a b' w
        by_cases ha : th.isAcc a = true
        · have hne : ¬self = a := fun h => hna (h ▸ ha)
          simp only [hne, false_and, if_false]
        · simp [ha]
    case Phase2av self v =>
      veil_dsimp only [ByzpaxosBPConProof.Next, ByzpaxosBPConProof.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hv, hacc, b, hle, hlt, h1c, hks, s', hs', rfl⟩ := hs
      dsimp only at h_inv_2av1'
      have hscan : List.foldl (fun best n => if ∃ b, th.ballotNumber b = n ∧ ((∃ mb mv hist, s.sent1b self b mb mv hist = true) ∨ ∃ v, s.sent2b self b v = true) then (n : Int) else best) (-1) (List.range ((th.ballotNumber b : Int) + 1).toNat) =
          List.foldl (fun best n => if ∃ b, th.ballotNumber b = n ∧ ((∃ mb mv hist, s.sent1b self b mb mv hist = true) ∨ ∃ v, s.sent2b self b v = true) then (n : Int) else best) (-1) (List.range (s.maxBal self + 1).toNat) := by
        have h1 := h_type_maxBal self hacc
        refine scan_extend _ _ (by omega) ?_
        intro n hn1 hn2 hP
        obtain ⟨b', hb', h1b | h2b⟩ := hP
        · obtain ⟨mb, mv, hist, h⟩ := h1b
          have := h_maxBal_1b self b' mb mv hist h hacc
          omega
        · obtain ⟨w, h⟩ := h2b
          have := h_maxBal_2b self b' w h hacc
          omega
      by_cases hcase : (¬ ∃ q, ∀ a, th.isAcc a = true → th.bqMember a q = true → s.sent2av a b v = true) ∧
          (∃ q, ∀ a, th.isAcc a = true → th.bqMember a q = true → (self = a ∨ s.sent2av a b v = true))
      · obtain ⟨hnpre, q, hq⟩ := hcase
        left
        refine ⟨.Leader2a b v, ?_⟩
        dsimp only [PConAbstract.relationalTransitionSystem]
        veil_dsimp only [PConAbstract.Next, PConAbstract.NextTr]
        simp only [nextSimp, substateSimp]
        dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
        refine ⟨hv, ?_, ?_, ?_⟩
        · intro w hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          obtain ⟨-, q', hq'⟩ := hw
          by_cases hwv : w = v
          · subst hwv; exact hnpre ⟨q', hq'⟩
          · obtain ⟨a, ha, h1, h2⟩ := hbqa q q'
            apply hwv
            refine (h_inv_2av1' a b v w ?_ ?_ ha).symm
            · rcases hq a ha h1 with h | h
              · subst h; simp
              · simp [h]
            · simp [hq' a ha h2]
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h1c, self, hacc, hks⟩
        · congr 1
          · funext x
            by_cases hx : self = x
            · subst hx; simp only [if_true, hacc]; exact hscan.symm
            · simp only [hx, if_false]
          · funext b' w
            by_cases hbw : b = b' ∧ v = w
            · obtain ⟨rfl, rfl⟩ := hbw
              rw [if_pos ⟨rfl, rfl⟩]
              symm
              simp only [hv, Bool.true_and, decide_eq_true_eq]
              refine ⟨q, fun a ha hqa => ?_⟩
              rcases hq a ha hqa with h | h
              · subst h; simp
              · simp [h]
            · rw [if_neg hbw]
              have hn : ∀ a, ¬(self = a ∧ b = b' ∧ v = w) := fun a h => hbw ⟨h.2.1, h.2.2⟩
              simp only [hn, if_false]
      · right
        dsimp only [PConRefinement.stateMap, PConRefinement.theoryMap]
        congr 1
        · funext x
          by_cases hx : self = x
          · subst hx; simp only [if_true, hacc]; exact hscan.symm
          · simp only [hx, if_false]
        · funext b' w
          by_cases hbw : b = b' ∧ v = w
          · obtain ⟨rfl, rfl⟩ := hbw
            congr 1
            simp only [decide_eq_decide]
            constructor
            · rintro ⟨q, hq⟩
              refine ⟨q, fun a ha hqa => ?_⟩
              simp [hq a ha hqa]
            · rintro ⟨q, hq⟩
              by_contra hnpre
              apply hcase
              refine ⟨hnpre, q, fun a ha hqa => ?_⟩
              have h := hq a ha hqa
              by_cases hsa : self = a
              · exact Or.inl hsa
              · simp only [hsa, false_and, if_false] at h
                exact Or.inr h
          · have hn : ∀ a, ¬(self = a ∧ b = b' ∧ v = w) := fun a h => hbw ⟨h.2.1, h.2.2⟩
            simp only [hn, if_false]

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem PConRefinement.refines : PConRefinement.Obligation := by
  apply PConRefinement.forwardSimulation
  unfold PConRefinement.BaselineInvariant
  intros
  apply ByzpaxosBPConProof.HeadCorrect
  assumption

#chain_audit PConRefinement.refines certificate ByzpaxosBPConProof
