import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«blocking-queue-split-chain».Original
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
# BlockingQueueSplit refines BlockingQueue

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Translation of `BlockingQueue_proofs/BlockingQueue.tla`
    (`Spec`, `Invariant`), as re-exported by `BlockingQueue_proofsDefs.tla` and
    asserted by `BlockingQueue_proofs.tla`.

    `Producers` and `Consumers` are disjoint (`ASSUME Assumption`), so they
    become two sorts and `waitSet \subseteq Producers \cup Consumers` is split
    into one relation per sort. `buffer : Seq(Producers)` is a list. -/
veil module BlockingQueue

type producer
type consumer

immutable individual bufCapacity : Nat

individual buffer : List producer
-- `waitSet`, split by sort: `waitP p` is `p \in waitSet`, `waitC c` is `c \in waitSet`.
relation waitP : producer → Bool
relation waitC : consumer → Bool

#gen_state

-- `ASSUME Assumption`
assumption [producers_nonempty] ∃ p : producer, p = p
assumption [consumers_nonempty] ∃ c : consumer, c = c
assumption [buf_capacity_positive] bufCapacity > 0

-- `Init == buffer = <<>> /\ waitSet = {}`
after_init {
  buffer := []
  waitP P := false
  waitC C := false
}

-- `\E p \in Producers : Put(p, p)`
action Put (p : producer) {
  require ¬ waitP p
  require buffer.length ≤ bufCapacity
  if buffer.length < bufCapacity then
    -- `buffer' = Append(buffer, p)`
    buffer := buffer ++ [p]
    -- `NotifyOther(Consumers)`
    if t :| waitC t then
      waitC t := false
  else
    -- `Len(buffer) = BufCapacity /\ Wait(p)`
    waitP p := true
}

-- `\E c \in Consumers : Get(c)`
action Get (c : consumer) {
  require ¬ waitC c
  if buffer ≠ [] then
    -- `buffer' = Tail(buffer)`
    buffer := buffer.tail
    -- `NotifyOther(Producers)`
    if t :| waitP t then
      waitP t := false
  else
    -- `buffer = <<>> /\ Wait(c)`
    waitC c := true
}

-- `Invariant == waitSet # (Producers \cup Consumers)`
safety [Invariant]
  ¬ ((∀ p : producer, waitP p) ∧ (∀ c : consumer, waitC c))

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end BlockingQueue

/-! ## Refinement map -/

-- Membership in the union of two sets over disjoint sorts.
refinement_map Implements {
  sorts
    producer := producer
    consumer := consumer
  theory_map th => { bufCapacity := th.bufCapacity }
  state_map c => { buffer := c.buffer, waitP := c.waitSetP, waitC := c.waitSetC }
}

#refinement_goal Implements : BlockingQueueSplit => BlockingQueue

/-! ## Forward simulation -/

open BlockingQueueSplit

theorem Implements.forwardSimulation : Implements.ProofObligation := by
  intro hInv
  unfold Implements.Obligation
  intro producer consumer _ _ _ _
  constructor
  · intro th ha
    exact ha
  · intro th s ha hi
    veil_dsimp only [BlockingQueueSplit.relationalTransitionSystem, BlockingQueueSplit.Init] at hi
    simp only [nextSimp, substateSimp] at hi
    veil_dsimp only [BlockingQueue.relationalTransitionSystem, BlockingQueue.Init]
    simp only [nextSimp, substateSimp]
    subst hi
    rfl
  · intro th s lbl post ha hr hs
    cases lbl with
    | Put p =>
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Put p, ?_⟩
      simp only [nextSimp, substateSimp]
      obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨h1, h2, ?_⟩
      by_cases hlt : List.length s.buffer < th.bufCapacity
      · rw [if_pos hlt] at h3
        by_cases hex : ∃ x, s.waitSetC x = true
        · rw [if_pos hex] at h3
          obtain ⟨x, hx, heq⟩ := h3
          subst heq
          simp only [Implements.stateMap, Implements.theoryMap, hlt, hex, if_true, ↓reduceIte]
          exact ⟨x, hx, rfl⟩
        · rw [if_neg hex] at h3
          subst h3
          simp only [Implements.stateMap, Implements.theoryMap, hlt, hex, if_true, if_false, ↓reduceIte]
      · rw [if_neg hlt] at h3
        subst h3
        simp only [Implements.stateMap, Implements.theoryMap, hlt, if_true, if_false, ↓reduceIte]
    | Get c =>
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Get c, ?_⟩
      simp only [nextSimp, substateSimp]
      obtain ⟨h1, h3⟩ := hs
      refine ⟨h1, ?_⟩
      by_cases hne : ¬s.buffer = []
      · rw [if_pos hne] at h3
        by_cases hex : ∃ x, s.waitSetP x = true
        · rw [if_pos hex] at h3
          obtain ⟨x, hx, heq⟩ := h3
          subst heq
          simp only [Implements.stateMap, Implements.theoryMap, hne, hex, if_true, ↓reduceIte, not_false_eq_true]
          exact ⟨x, hx, rfl⟩
        · rw [if_neg hex] at h3
          subst h3
          simp only [Implements.stateMap, Implements.theoryMap, hne, hex, if_true, if_false, ↓reduceIte, not_false_eq_true]
      · rw [if_neg hne] at h3
        subst h3
        simp only [Implements.stateMap, Implements.theoryMap, hne, if_true, if_false, ↓reduceIte, not_false_eq_true]
    | stutter =>
      right
      simp only [nextSimp, substateSimp] at hs
      subst post
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem Implements.refines : Implements.Obligation := by
  apply Implements.forwardSimulation
  unfold Implements.BaselineInvariant
  intros
  apply BlockingQueueSplit.HeadCorrect
  assumption

#chain_audit Implements.refines certificate BlockingQueueSplit
