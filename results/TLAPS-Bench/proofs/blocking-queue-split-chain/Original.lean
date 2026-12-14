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
import VeilRefinement
import VeilChain
import ShrinkVCPremises

/-! Translation of `BlockingQueueSplit_proofs/BlockingQueueSplit.tla`
    (`Spec`) and of `A!Invariant`, where
    `A == INSTANCE BlockingQueue WITH waitSet <- (waitSetC \cup waitSetP)`
    (`BlockingQueueSplit_proofs/BlockingQueue.tla`), as asserted by
    `BlockingQueueSplit_proofs.tla`.

    `Producers` and `Consumers` are disjoint sorts. `waitSetP` only ever
    receives producers (`Put(p, p)`) and `waitSetC` only consumers (`Get(c)`),
    so each is a relation over its own sort. `buffer : Seq(Producers)` is a list. -/
veil module BlockingQueueSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- Argument (not a CTI): the last consumer to wait saw an empty buffer; after that,
-- any successful Put wakes a consumer and no Get can run while all consumers wait,
-- so while every consumer waits the buffer stays empty.
-- components: consumers
invariant [all_consumers_waiting_empty] (∀ c : consumer, waitSetC c) → buffer = []

-- Argument (not a CTI): symmetric; the last producer to wait saw a full buffer; any
-- successful Get wakes a producer and no successful Put can run while all producers
-- wait, so while every producer waits the buffer stays full.
-- components: producers
invariant [all_producers_waiting_full] (∀ p : producer, waitSetP p) → buffer.length = bufCapacity

-- Safety: both at once would give 0 = buffer.length = bufCapacity > 0.
derive [Invariant] from [all_consumers_waiting_empty, all_producers_waiting_full]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Invariant_derived (ρ : Type) (σ : Type) (producer : Type) [producer_dec_eq : DecidableEq.{1} producer]
    [producer_inhabited : Inhabited.{1} producer] (consumer : Type) [consumer_dec_eq : DecidableEq.{1} consumer]
    [consumer_inhabited : Inhabited.{1} consumer] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain producer consumer __veil_f)
          (State.Label.toCodomain producer consumer __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain producer consumer __veil_f)
          (State.Label.toCodomain producer consumer __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory producer consumer) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited ρ_sub
          th) →
        (@all_consumers_waiting_empty ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq
            consumer_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@all_producers_waiting_full ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq
              consumer_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@Invariant ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [all_consumers_waiting_empty, all_producers_waiting_full] (assumptions := [buf_capacity_positive])
  intro hP
  by_contra hC
  have hC' : ∀ c, st.waitSetC c = true := by
    intro c
    by_contra hc
    exact hC ⟨c, by simpa using hc⟩
  have h1 := h_all_producers_waiting_full hP
  have h2 := h_all_consumers_waiting_empty hC'
  rw [h2] at h1
  simp at h1
  omega
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/blocking-queue-split-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end BlockingQueueSplit
