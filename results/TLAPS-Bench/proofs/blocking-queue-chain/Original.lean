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
import VeilRefinement.Frontend
import VeilChain
import ShrinkVCPremises

/-! Translation of `BlockingQueue_proofs/BlockingQueue.tla`
    (`Spec`, `Invariant`), as re-exported by `BlockingQueue_proofsDefs.tla` and
    asserted by `BlockingQueue_proofs.tla`.

    `Producers` and `Consumers` are disjoint (`ASSUME Assumption`), so they
    become two sorts and `waitSet \subseteq Producers \cup Consumers` is split
    into one relation per sort. `buffer : Seq(Producers)` is a list. -/

veil module BlockingQueue

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- The build's draft invariant
-- Draft invariant for version 0 (the target). Classic BlockingQueue IInv:
-- TypeInv's length bound, plus "empty buffer => some producer awake" and
-- "full buffer => some consumer awake". Together with `Invariant` these are
-- inductive by hand: Put on a full buffer puts p to sleep, but some consumer is
-- awake (full_some_consumer_awake); Get on an empty buffer puts c to sleep, but
-- some producer is awake (empty_some_producer_awake). A Put that fills the
-- buffer wakes a waiting consumer (or none waits); a Get that empties it wakes a
-- waiting producer (or none waits).

-- Put appends only below capacity; Get only shortens.
invariant [buffer_bounded] buffer.length ≤ bufCapacity

-- Get on an empty buffer sends a consumer to wait; some producer must be awake.
invariant [empty_some_producer_awake] buffer = [] → ∃ p : producer, ¬ waitP p

-- Put on a full buffer sends a producer to wait; some consumer must be awake.
invariant [full_some_consumer_awake] buffer.length = bufCapacity → ∃ c : consumer, ¬ waitC c
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem initializer_buffer_bounded (ρ : Type) (σ : Type) (producer : Type) [producer_dec_eq : DecidableEq.{1} producer]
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
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited χ
        χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited ρ_sub)
      (fun _ _ => True)
      (@buffer_bounded ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited χ
        χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named

@[veil]
theorem Put_buffer_bounded (ρ : Type) (σ : Type) (producer : Type) [producer_dec_eq : DecidableEq.{1} producer]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory producer consumer) ρ]
    [Put_dec_0 : veil_delta% @BlockingQueue.Put._veil_dec_type_0 χ consumer producer χ_rep] :
    ∀ (p : producer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Put.ext ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Put_dec_0 p)
        (@Assumptions ρ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited ρ_sub)
        (@Invariants ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@buffer_bounded ρ σ producer producer_dec_eq producer_inhabited consumer consumer_dec_eq consumer_inhabited χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [buffer_bounded]
  intro _ _
  split <;> (try split) <;> intros <;> omega
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/blocking-queue-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end BlockingQueue
