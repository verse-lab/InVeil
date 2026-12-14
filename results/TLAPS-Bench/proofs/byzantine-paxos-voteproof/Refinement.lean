import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«byzantine-paxos-voteproof».Original
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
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
# ByzpaxosVoteProof refines ByzpaxosConsensus

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Translation of `ConsensusModel.tla`
    and `ConsensusDefs.tla` (`TypeOK`, `Inv`).

    `chosen` is a relation over the `value` sort, so `chosen \subseteq Value`
    is a sort fact. `IsFiniteSet(chosen)` is *not* a sort fact for a relation,
    but `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` is equivalent to
    "`chosen` has at most one element", which is what the clause states. -/
veil module ByzpaxosConsensus

type value

relation chosen : value → Bool

#gen_state

-- `ASSUME ValueNonempty == Value # {}` (also implied by `type`'s `Inhabited`).
assumption [ValueNonempty] ∃ v : value, v = v

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == chosen = {} /\ \E v \in Value : chosen' = {v}
-- (named `Choose`: Veil reserves `Next`)
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen U := if U = v then true else false
}

-- `Inv == TypeOK /\ Cardinality(chosen) \leq 1`, with
-- `TypeOK == chosen \subseteq Value /\ IsFiniteSet(chosen)`.
safety [Inv]
  chosen V1 ∧ chosen V2 → V1 = V2

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end ByzpaxosConsensus

/-! ## Refinement map -/

refinement_map VT3 {
  sorts value := value
  state_map c => { chosen := fun v => decide (∃ q, th.isQuorum q ∧
    ∃ b, ∀ a, TLA.FinSet.mem a q → th.hasVote c.current a b v) }
}

#refinement_goal VT3 : ByzpaxosVoteProof => ByzpaxosConsensus

/-! ## Forward simulation -/

open ByzpaxosVoteProof

open Classical

/-- Simulation at a fixed interpretation of the model parameters. -/
theorem VT3.forwardSimulation (acceptor value ballot aset snapshot : Type)
    [acceptor_dec_eq : DecidableEq acceptor] [acceptor_inhabited : Inhabited acceptor]
    [value_dec_eq : DecidableEq value] [value_inhabited : Inhabited value]
    [ballot_dec_eq : DecidableEq ballot] [ballot_inhabited : Inhabited ballot]
    [aset_dec_eq : DecidableEq aset] [aset_inhabited : Inhabited aset]
    [snapshot_dec_eq : DecidableEq snapshot] [snapshot_inhabited : Inhabited snapshot]
    [aSet : TLA.FinSet acceptor aset]
    (hInv : ∀ th s, (relationalTransitionSystem acceptor value ballot aset snapshot).reachable th s →
      Invariants (Theory acceptor value ballot aset snapshot) (State (FieldAbstractType acceptor value ballot aset snapshot))
        acceptor value ballot aset snapshot (FieldAbstractType acceptor value ballot aset snapshot) th s) :
    VeilChain.Simulation (relationalTransitionSystem acceptor value ballot aset snapshot)
      (ByzpaxosConsensus.relationalTransitionSystem value)
      (VT3.theoryMap acceptor value ballot aset snapshot) (VT3.stateMap acceptor value ballot aset snapshot)
      (relationalTransitionSystem acceptor value ballot aset snapshot).reachable := by
  constructor
  · intro th _
    exact ⟨default, rfl⟩
  · intro th s has hi
    dsimp only [relationalTransitionSystem, Init] at hi
    dsimp only [ByzpaxosConsensus.relationalTransitionSystem, ByzpaxosConsensus.Init]
    simp only [nextSimp, substateSimp] at hi ⊢
    have hcur : s.current = th.initialSnapshot := by rw [← hi]; rfl
    dsimp only [relationalTransitionSystem, Assumptions] at has
    obtain ⟨hQA, -, -, -, -, -, -, -, -, -, -, -, -, hInitV, -, -, -, -, -, -⟩ := has
    simp only [QA, initialVotes, nextSimp, substateSimp] at hQA hInitV
    simp only [VT3.stateMap]
    rw [hcur]
    show ({ chosen := fun x => false } : ByzpaxosConsensus.State (ByzpaxosConsensus.FieldAbstractType value)) = _
    congr 1
    funext v
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨q, hq, b, hb⟩
    obtain ⟨a, ha, -⟩ := hQA q q hq hq
    exact hInitV a b v (hb a ha)
  · intro th s lbl post has hr hs
    have hpost : (relationalTransitionSystem acceptor value ballot aset snapshot).reachable th post := .step _ _ hr ⟨lbl, hs⟩
    have hI := hInv th s hr
    have hI' := hInv th post hpost
    simp only [Invariants] at hI hI'
    obtain ⟨-, -, -, -, -, -, -, hU⟩ := hI
    obtain ⟨-, -, -, -, -, -, -, hU'⟩ := hI'
    simp only [chosenUnique, chosen, votes, nextSimp, substateSimp] at hU hU'
    dsimp only [relationalTransitionSystem, Assumptions] at has
    obtain ⟨hQA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRaiseV, -, hRecV, -, -⟩ := has
    simp only [QA, raiseVotes, recordVotes, nextSimp, substateSimp] at hQA hRaiseV hRecV
    cases lbl with
    | IncreaseMaxBal self b =>
      dsimp only [relationalTransitionSystem, Next, NextAct] at hs
      rw [IncreaseMaxBal.ext.derived_eq] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨-, hs⟩ := hs
      have hcur : post.current = th.raiseBallot s.current self b := by rw [← hs]; rfl
      right
      simp only [VT3.stateMap]
      rw [hcur]
      congr 1
      funext x
      rw [decide_eq_decide]
      simp only [hRaiseV]
    | VoteFor self b v =>
      dsimp only [relationalTransitionSystem, Next, NextAct] at hs
      rw [VoteFor.ext.derived_eq] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨-, -, -, -, hs⟩ := hs
      have hcur : post.current = th.recordVote s.current self b v := by rw [← hs]; rfl
      have hU2 : ∀ v1 v2 : value, (∃ q, th.isQuorum q = true ∧ ∃ b, ∀ a, TLA.FinSet.mem a q = true → th.hasVote post.current a b v1 = true) → (∃ q, th.isQuorum q = true ∧ ∃ b, ∀ a, TLA.FinSet.mem a q = true → th.hasVote post.current a b v2 = true) → v1 = v2 := hU'
      rw [hcur] at hU2
      have hmono : ∀ x : value, (∃ q, th.isQuorum q = true ∧ ∃ b, ∀ a, TLA.FinSet.mem a q = true → th.hasVote s.current a b x = true) → (∃ q, th.isQuorum q = true ∧ ∃ b', ∀ a, TLA.FinSet.mem a q = true → th.hasVote (th.recordVote s.current self b v) a b' x = true) := by
        rintro x ⟨q, hq, b', hb'⟩
        exact ⟨q, hq, b', fun a ha => (hRecV _ _ _ _ _ _ _).2 (Or.inr (hb' a ha))⟩
      simp only [VT3.stateMap]
      rw [hcur]
      by_cases h1 : ∃ u, (∃ q, th.isQuorum q = true ∧ ∃ b', ∀ a, TLA.FinSet.mem a q = true → th.hasVote (th.recordVote s.current self b v) a b' u = true)
      · obtain ⟨u, hu⟩ := h1
        by_cases h2 : ∃ w, (∃ q, th.isQuorum q = true ∧ ∃ b', ∀ a, TLA.FinSet.mem a q = true → th.hasVote s.current a b' w = true)
        · obtain ⟨w, hw⟩ := h2
          have hwu : w = u := hU2 w u (hmono w hw) hu
          subst hwu
          right
          congr 1
          funext x
          rw [decide_eq_decide]
          constructor
          · exact hmono x
          · intro hx
            have : x = w := hU2 x w hx hu
            subst this
            exact hw
        · left
          refine ⟨ByzpaxosConsensus.Label.Choose u, ?_⟩
          dsimp only [ByzpaxosConsensus.relationalTransitionSystem, ByzpaxosConsensus.Next, ByzpaxosConsensus.NextAct]
          rw [ByzpaxosConsensus.Choose.ext.derived_eq]
          simp only [nextSimp, substateSimp]
          refine ⟨fun w hw => h2 ⟨w, of_decide_eq_true hw⟩, ?_⟩
          show ({ chosen := _ } : ByzpaxosConsensus.State (ByzpaxosConsensus.FieldAbstractType value)) = _
          congr 1
          funext x
          by_cases hx : x = u
          · subst hx
            rw [if_pos rfl]
            exact (decide_eq_true hu).symm
          · rw [if_neg hx]
            symm
            rw [decide_eq_false_iff_not]
            intro hx'
            exact hx (hU2 x u hx' hu)
      · right
        congr 1
        funext x
        rw [decide_eq_decide]
        constructor
        · exact hmono x
        · intro hx; exact absurd ⟨x, hx⟩ h1
    | stutter =>
      dsimp only [relationalTransitionSystem, Next, NextAct] at hs
      rw [stutter.ext.derived_eq] at hs
      simp only [nextSimp, substateSimp] at hs
      subst hs
      right
      rfl

/-- The safety proof establishes the invariant for `Finset acceptor`. -/
theorem VT3.refines (acceptor value ballot snapshot : Type)
    [Inhabited acceptor] [Inhabited value] [Inhabited ballot] [Inhabited snapshot] :
    VeilChain.Simulation (relationalTransitionSystem acceptor value ballot (Finset acceptor) snapshot)
      (ByzpaxosConsensus.relationalTransitionSystem value)
      (VT3.theoryMap acceptor value ballot (Finset acceptor) snapshot) (VT3.stateMap acceptor value ballot (Finset acceptor) snapshot)
      (relationalTransitionSystem acceptor value ballot (Finset acceptor) snapshot).reachable := by
  apply VT3.forwardSimulation
  exact ByzpaxosVoteProof.HeadCorrect acceptor value ballot snapshot

#chain_audit VT3.refines certificate ByzpaxosVoteProof
