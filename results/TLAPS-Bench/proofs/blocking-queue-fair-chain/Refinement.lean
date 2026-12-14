import VeilRefinement
import VeilChain
import ShrinkVCPremises
import VeilRefinement.Goal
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
# BlockingQueueFairConcrete refines BlockingQueueSplitConcrete

The forward simulation is applied to the invariant on reachable states below.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Translation of `BlockingQueueSplit_proofs/BlockingQueueSplit.tla`
    (`Spec`) and of `A!Invariant`, where
    `A == INSTANCE BlockingQueue WITH waitSet <- (waitSetC \cup waitSetP)`
    (`BlockingQueueSplit_proofs/BlockingQueue.tla`), as asserted by
    `BlockingQueueSplit_proofs.tla`.

    `Producers` and `Consumers` are disjoint sorts. `waitSetP` only ever
    receives producers (`Put(p, p)`) and `waitSetC` only consumers (`Get(c)`),
    so each is a relation over its own sort. `buffer : Seq(Producers)` is a list. -/
veil module BlockingQueueSplitConcrete

type producer
type consumer

immutable individual bufCapacity : Nat

individual buffer : List producer
relation waitSetP : producer → Bool
relation waitSetC : consumer → Bool

#gen_state

-- `ASSUME Assumption`
assumption [producers_nonempty] ∃ p : producer, p = p
assumption [consumers_nonempty] ∃ c : consumer, c = c
assumption [buf_capacity_positive] bufCapacity > 0

-- `Init == buffer = <<>> /\ waitSetC = {} /\ waitSetP = {}`
after_init {
  buffer := []
  waitSetP P := false
  waitSetC C := false
}

-- `\E p \in Producers : Put(p, p)`
action Put (p : producer) {
  require ¬ waitSetP p
  require buffer.length ≤ bufCapacity
  if buffer.length < bufCapacity then
    -- `buffer' = Append(buffer, p)`
    buffer := buffer ++ [p]
    -- `NotifyOther(waitSetC)`: remove some element if non-empty
    if x :| waitSetC x then
      waitSetC x := false
  else
    -- `Len(buffer) = BufCapacity /\ Wait(waitSetP, p)`
    waitSetP p := true
}

-- `\E c \in Consumers : Get(c)`
action Get (c : consumer) {
  require ¬ waitSetC c
  if buffer ≠ [] then
    -- `buffer' = Tail(buffer)`
    buffer := buffer.tail
    -- `NotifyOther(waitSetP)`
    if x :| waitSetP x then
      waitSetP x := false
  else
    -- `buffer = <<>> /\ Wait(waitSetC, c)`
    waitSetC c := true
}

-- The source bracketed Next allows an unchanged state.
action stutter { pure () }

-- `A!Invariant == (waitSetC \cup waitSetP) # (Producers \cup Consumers)`
safety [Invariant]
  ¬ ((∀ p : producer, waitSetP p) ∧ (∀ c : consumer, waitSetC c))

ghost relation queueWaiters (oldP : producer → Bool) (oldC : consumer → Bool) :=
  (∀ p, waitSetP p ↔ oldP p) ∧ (∀ c, waitSetC c ↔ oldC c)

ghost relation queueStep (oldBuffer : List producer) (oldP : producer → Bool)
    (oldC : consumer → Bool) :=
  (buffer = oldBuffer ∧ queueWaiters oldP oldC) ∨
  (∃ p : producer, ¬ oldP p ∧
    ((oldBuffer.length < bufCapacity ∧ buffer = oldBuffer ++ [p] ∧
       (∀ q, waitSetP q ↔ oldP q) ∧
       (((∀ c, ¬ oldC c) ∧ (∀ c, ¬ waitSetC c)) ∨
        ∃ removed : consumer, oldC removed ∧ (∀ c, waitSetC c ↔ oldC c ∧ c ≠ removed))) ∨
     (oldBuffer.length = bufCapacity ∧ buffer = oldBuffer ∧
       (∀ q, waitSetP q ↔ oldP q ∨ q = p) ∧ (∀ c, waitSetC c ↔ oldC c)))) ∨
  (∃ c : consumer, ¬ oldC c ∧
    ((oldBuffer ≠ [] ∧ buffer = oldBuffer.tail ∧
       (∀ d, waitSetC d ↔ oldC d) ∧
       (((∀ p, ¬ oldP p) ∧ (∀ p, ¬ waitSetP p)) ∨
        ∃ removed : producer, oldP removed ∧ (∀ p, waitSetP p ↔ oldP p ∧ p ≠ removed))) ∨
     (oldBuffer = [] ∧ buffer = oldBuffer ∧
       (∀ d, waitSetC d ↔ oldC d ∨ d = c) ∧ (∀ p, waitSetP p ↔ oldP p))))

temporal (only := verify) [Implements]
  ⌜ buffer = [] ∧ (∀ p : producer, ¬ waitSetP p) ∧ (∀ c : consumer, ¬ waitSetC c) ⌝ ∧
  ∀ oldBuffer : List producer, ∀ oldP : producer → Bool, ∀ oldC : consumer → Bool,
    □ (⌜ buffer = oldBuffer ∧ queueWaiters oldP oldC ⌝ → ◯ ⌜ queueStep oldBuffer oldP oldC ⌝)

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end BlockingQueueSplitConcrete

/-! ## Concrete model and invariants -/

/-! `BlockingQueueFair.tla`.
    The wait sequences encode FIFO notification. The source Spec has no
    temporal fairness condition. -/
veil module BlockingQueueFairConcrete

type producer
type consumer

immutable individual bufCapacity : Nat

individual buffer : List producer
individual waitSeqP : List producer
individual waitSeqC : List consumer

#gen_state

assumption [producers_nonempty] ∃ p : producer, p = p
assumption [consumers_nonempty] ∃ c : consumer, c = c
assumption [buf_capacity_positive] bufCapacity > 0

after_init {
  buffer := []
  waitSeqP := []
  waitSeqC := []
}

action Put (p : producer) {
  require p ∉ waitSeqP
  require buffer.length ≤ bufCapacity
  if buffer.length < bufCapacity then
    buffer := buffer ++ [p]
    waitSeqC := waitSeqC.tail
  else
    waitSeqP := waitSeqP ++ [p]
}

action Get (c : consumer) {
  require c ∉ waitSeqC
  if buffer ≠ [] then
    buffer := buffer.tail
    waitSeqP := waitSeqP.tail
  else
    waitSeqC := waitSeqC ++ [c]
}

-- The source bracketed Next allows an unchanged state.
action stutter { pure () }

-- The split model observes the ranges of the two waiter sequences.
ghost relation waitsP (p : producer) := p ∈ waitSeqP
ghost relation waitsC (c : consumer) := c ∈ waitSeqC

ghost relation queueWaiters (oldP : producer → Bool) (oldC : consumer → Bool) :=
  (∀ p, waitsP p ↔ oldP p) ∧ (∀ c, waitsC c ↔ oldC c)

ghost relation queueStep (oldBuffer : List producer) (oldP : producer → Bool)
    (oldC : consumer → Bool) :=
  (buffer = oldBuffer ∧ queueWaiters oldP oldC) ∨
  (∃ p : producer, ¬ oldP p ∧
    ((oldBuffer.length < bufCapacity ∧ buffer = oldBuffer ++ [p] ∧
       (∀ q, waitsP q ↔ oldP q) ∧
       (((∀ c, ¬ oldC c) ∧ (∀ c, ¬ waitsC c)) ∨
        ∃ removed : consumer, oldC removed ∧ (∀ c, waitsC c ↔ oldC c ∧ c ≠ removed))) ∨
     (oldBuffer.length = bufCapacity ∧ buffer = oldBuffer ∧
       (∀ q, waitsP q ↔ oldP q ∨ q = p) ∧ (∀ c, waitsC c ↔ oldC c)))) ∨
  (∃ c : consumer, ¬ oldC c ∧
    ((oldBuffer ≠ [] ∧ buffer = oldBuffer.tail ∧
       (∀ d, waitsC d ↔ oldC d) ∧
       (((∀ p, ¬ oldP p) ∧ (∀ p, ¬ waitsP p)) ∨
        ∃ removed : producer, oldP removed ∧ (∀ p, waitsP p ↔ oldP p ∧ p ≠ removed))) ∨
     (oldBuffer = [] ∧ buffer = oldBuffer ∧
       (∀ d, waitsC d ↔ oldC d ∨ d = c) ∧ (∀ p, waitsP p ↔ oldP p))))

-- Representation clauses: the wait sequences encode the abstract wait sets.
-- The refinement map reads each sequence as the set of its elements, so
-- `waitSeqC.tail` (resp. `waitSeqP.tail`) must drop exactly its head from
-- that set: each sequence holds no duplicates. (Get/Put append only a
-- non-member, guarded by `c ∉ waitSeqC` / `p ∉ waitSeqP`.)
-- components: waitP
invariant [waitSeqP_nodup] waitSeqP.Nodup
-- components: waitC
invariant [waitSeqC_nodup] waitSeqC.Nodup
set_option synthInstance.maxHeartbeats 0
#gen_spec

prove_veil_invariant_goals initializer [waitSeqP_nodup, waitSeqC_nodup] using wp by
  unveil_named

prove_veil_invariant_goals Put [waitSeqP_nodup, waitSeqC_nodup] using wp by
  unveil_named [waitSeqP_nodup, waitSeqC_nodup]
  case waitSeqP_nodup =>
    intro hp hb
    split_ifs
    · exact h_waitSeqP_nodup
    · show (st.waitSeqP ++ [p]).Nodup
      simp [List.nodup_append, h_waitSeqP_nodup, hp]
      grind
  case waitSeqC_nodup =>
    intro hp hb
    split_ifs
    · intro _; exact h_waitSeqC_nodup.sublist (List.tail_sublist _)
    · intro _; exact h_waitSeqC_nodup

prove_veil_invariant_goals Get [waitSeqP_nodup, waitSeqC_nodup] using wp by
  unveil_named [waitSeqP_nodup, waitSeqC_nodup]
  case waitSeqP_nodup =>
    intro hc
    split_ifs
    · exact h_waitSeqP_nodup
    · exact h_waitSeqP_nodup.sublist (List.tail_sublist _)
  case waitSeqC_nodup =>
    intro hc
    split_ifs
    · intro _
      show (st.waitSeqC ++ [c]).Nodup
      simp [List.nodup_append, h_waitSeqC_nodup, hc]
      grind
    · intro _; exact h_waitSeqC_nodup

#shrink_vc_premises "results/TLAPS-Bench/proofs/blocking-queue-fair-chain/Premises.json"

-- Check the induction conditions and prove the invariant for every reachable state.
#inveil_gen_theorems (certificate := HeadCorrect)

end BlockingQueueFairConcrete

/-! ## Refinement map -/

-- The TLA+ range of each notification queue is its wait set.
refinement_map SplitSpec {
  sorts
    producer := producer
    consumer := consumer
  theory_map th => { bufCapacity := th.bufCapacity }
  state_map c => {
    buffer := c.buffer
    waitSetP := fun p => decide (p ∈ c.waitSeqP)
    waitSetC := fun p => decide (p ∈ c.waitSeqC)
  }
}

#refinement_goal SplitSpec : BlockingQueueFairConcrete => BlockingQueueSplitConcrete

/-! ## Forward simulation -/

open BlockingQueueFairConcrete

theorem SplitSpec.forwardSimulation : SplitSpec.ProofObligation := by
  intro hInv
  unfold SplitSpec.Obligation
  unfold SplitSpec.BaselineInvariant at hInv
  intro producer consumer _ _ _ _
  have happP : ∀ l1 l2 : List producer, Append.append l1 l2 = l1 ++ l2 := fun _ _ => rfl
  have happC : ∀ l1 l2 : List consumer, Append.append l1 l2 = l1 ++ l2 := fun _ _ => rfl
  constructor
  · intro th ha
    exact ha
  · intro th s ha hi
    change ({buffer := [], waitSeqP := [], waitSeqC := []} : State (FieldAbstractType producer consumer)) = s at hi
    subst s
    rfl
  · intro th s lbl post ha hr hs
    have hValid := hInv producer consumer th s hr
    simp only [Invariants] at hValid
    obtain ⟨hnodupP, hnodupC⟩ := hValid
    change s.waitSeqP.Nodup at hnodupP
    change s.waitSeqC.Nodup at hnodupC
    cases lbl with
    | Put p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hp, hlen, hpost⟩ := hs
      left
      refine ⟨BlockingQueueSplitConcrete.Label.Put p, ?_⟩
      simp only [nextSimp, substateSimp]
      simp only [SplitSpec.stateMap, SplitSpec.theoryMap]
      refine ⟨by simpa using hp, hlen, ?_⟩
      by_cases hlt : List.length s.buffer < th.bufCapacity
      · simp only [hlt, ↓reduceIte] at hpost ⊢
        subst post
        dsimp only
        by_cases hex : ∃ x, decide (x ∈ s.waitSeqC) = true
        · simp only [hex, ↓reduceIte]
          have hne : s.waitSeqC ≠ [] := by
            obtain ⟨x, hx⟩ := hex
            intro h
            simp [h] at hx
          obtain ⟨c, rest, hC⟩ := List.exists_cons_of_ne_nil hne
          have hnd := hnodupC
          rw [hC] at hnd
          have hcr : c ∉ rest := (List.nodup_cons.mp hnd).1
          refine ⟨c, by simp [hC], ?_⟩
          congr 1
          funext d
          simp only [hC, List.tail_cons]
          by_cases hd : c = d
          · subst hd; simp [hcr]
          · simp [hd, Ne.symm hd]
        · simp only [hex, ↓reduceIte]
          have hnil : s.waitSeqC = [] := by
            cases h : s.waitSeqC with
            | nil => rfl
            | cons x xs => exact absurd ⟨x, by simp [h]⟩ hex
          rw [hnil]
          rfl
      · simp only [hlt, ↓reduceIte] at hpost ⊢
        subst post
        dsimp only
        congr 1
        funext d
        simp only [happP, List.mem_append, List.mem_singleton]
        by_cases hd : p = d
        · subst hd; simp
        · simp [hd, Ne.symm hd]
    | Get c =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hc, hpost⟩ := hs
      left
      refine ⟨BlockingQueueSplitConcrete.Label.Get c, ?_⟩
      simp only [nextSimp, substateSimp]
      simp only [SplitSpec.stateMap, SplitSpec.theoryMap]
      refine ⟨by simpa using hc, ?_⟩
      by_cases hb : s.buffer = []
      · simp only [hb, not_true_eq_false, ↓reduceIte] at hpost ⊢
        subst post
        dsimp only
        congr 1
        funext d
        simp only [happC, List.mem_append, List.mem_singleton]
        by_cases hd : c = d
        · subst hd; simp
        · simp [hd, Ne.symm hd]
      · simp only [hb, not_false_eq_true, ↓reduceIte] at hpost ⊢
        subst post
        dsimp only
        by_cases hex : ∃ x, decide (x ∈ s.waitSeqP) = true
        · simp only [hex, ↓reduceIte]
          have hne : s.waitSeqP ≠ [] := by
            obtain ⟨x, hx⟩ := hex
            intro h
            simp [h] at hx
          obtain ⟨q, rest, hP⟩ := List.exists_cons_of_ne_nil hne
          have hnd := hnodupP
          rw [hP] at hnd
          have hqr : q ∉ rest := (List.nodup_cons.mp hnd).1
          refine ⟨q, by simp [hP], ?_⟩
          congr 1
          funext d
          simp only [hP, List.tail_cons]
          by_cases hd : q = d
          · subst hd; simp [hqr]
          · simp [hd, Ne.symm hd]
        · simp only [hex, ↓reduceIte]
          have hnil : s.waitSeqP = [] := by
            cases h : s.waitSeqP with
            | nil => rfl
            | cons x xs => exact absurd ⟨x, by simp [h]⟩ hex
          rw [hnil]
          rfl
    | stutter =>
      simp only [nextSimp, substateSimp] at hs
      right
      subst hs
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem SplitSpec.refines : SplitSpec.Obligation := by
  apply SplitSpec.forwardSimulation
  unfold SplitSpec.BaselineInvariant
  intros
  apply BlockingQueueFairConcrete.HeadCorrect
  assumption

#chain_audit SplitSpec.refines certificate BlockingQueueFairConcrete
