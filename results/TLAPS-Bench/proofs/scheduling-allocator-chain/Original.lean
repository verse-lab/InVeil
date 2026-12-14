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
import VeilRefinement.TLA.Sequences
import VeilRefinement.TLA.FinSet
import VeilChain
import ShrinkVCPremises

/-! Source SchedulingAllocator_proof.tla.
Set predicates retain empty source domains; integer finite-set witnesses impose
no test bound. Scheduling sequences are opaque extensional finite functions. -/

veil module SchedulingAllocator

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type client
type resource
immutable relation Clients : client → Bool
immutable relation Resources : resource → Bool

-- Witnesses of `IsFiniteSet(Resources)` and `ClientsFinite` (see the
-- assumptions below).
immutable individual numResources : Int
immutable function resourceIdx : resource → Int
immutable individual numClients : Int
immutable function clientIdx : client → Int

type resourceSet
instantiate resources : TLA.FinSet resource resourceSet
open TLA

immutable function rowDiff : resourceSet → resourceSet → resourceSet

type requests
immutable individual requestEmpty : requests
immutable function requestRow : requests → client → resourceSet
immutable function requestUpdate : requests → client → resourceSet → requests
individual unsatMap : requests
relation alloc : client → resource → Bool
type clientSeq
instantiate queue : TLA.TSeq client clientSeq
immutable function outsideUnsat : requests → client → resource → Bool
immutable function seqDrop : clientSeq → Int → clientSeq
individual sched : clientSeq

#gen_state
prove_on_instantiation { resourceSet := Finset resource, clientSeq := List client }

ghost relation unsatOf (c : client) (r : resource) := FinSet.mem r (requestRow unsatMap c)

-- `ASSUME IsFiniteSet(Resources)` and `ASSUME ClientsFinite ==
-- IsFiniteSet(Clients)`: `resourceIdx`/`clientIdx` inject each sort into
-- `0 .. n-1`. A set is finite iff such an injection exists, and the
-- witnesses are universally quantified theory constants, so these
-- assumptions are the two `IsFiniteSet`s with their existentials
-- Skolemized.
assumption [resources_finite_range] ∀ r : resource, Resources r → 0 ≤ resourceIdx r ∧ resourceIdx r < numResources
assumption [resources_finite_injective]
  ∀ r1 r2 : resource, Resources r1 → Resources r2 → resourceIdx r1 = resourceIdx r2 → r1 = r2
assumption [clients_finite_range] ∀ c : client, Clients c → 0 ≤ clientIdx c ∧ clientIdx c < numClients
assumption [clients_finite_injective]
  ∀ c1 c2 : client, Clients c1 → Clients c2 → clientIdx c1 = clientIdx c2 → c1 = c2

assumption [row_empty] ∀ r : resource, ¬ FinSet.mem r (FinSet.empty : resourceSet)
assumption [row_insert] ∀ (s : resourceSet) (r rr : resource),
  FinSet.mem rr (FinSet.insert r s) ↔ rr = r ∨ FinSet.mem rr s
assumption [row_diff] ∀ s t r, FinSet.mem r (rowDiff s t) ↔ FinSet.mem r s ∧ ¬ FinSet.mem r t
assumption [row_extensional] ∀ s t : resourceSet, (∀ r : resource, FinSet.mem r s = FinSet.mem r t) → s = t
assumption [request_empty] ∀ c, requestRow requestEmpty c = FinSet.empty
assumption [request_outside] ∀ m c, ¬ Clients c → requestRow m c = FinSet.empty
assumption [request_update] ∀ m c s cc,
  requestRow (requestUpdate m c s) cc =
    (if Clients c ∧ cc = c then s else requestRow m cc)
assumption [request_extensional] ∀ m n,
  (∀ c, Clients c → requestRow m c = requestRow n c) → m = n

assumption [seq_length_nonneg] ∀ (s : clientSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : clientSeq) = 0
assumption [seq_extensional] ∀ (s t : clientSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ (s : clientSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : clientSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : clientSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [seq_concat_length] ∀ (s t : clientSeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [seq_concat_left] ∀ (s t : clientSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [seq_concat_right] ∀ (s t : clientSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [seq_drop_length] ∀ (s : clientSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s → TSeq.len (seqDrop s i) = TSeq.len s - 1
assumption [seq_drop_entry] ∀ (s : clientSeq) (i k : Int), 1 ≤ i → i ≤ TSeq.len s → 1 ≤ k → k < TSeq.len s →
  TSeq.nth (seqDrop s i) k = TSeq.nth s (if k < i then k else k + 1)

-- `available == Resources \ (UNION {alloc[c] : c \in Clients})`
ghost relation available (r : resource) := Resources r ∧ ∀ c : client, Clients c → ¬ alloc c r

ghost relation ReadUnsat (c : client) (r : resource) :=
  if Clients c then FinSet.mem r (requestRow unsatMap c) else outsideUnsat unsatMap c r

-- `c \in Range(sched)`
ghost relation inSched (c : client) := ∃ k : Int, 1 ≤ k ∧ k ≤ TSeq.len sched ∧ TSeq.nth sched k = c

-- `c \in toSchedule == unsat[c] # {} /\ c \notin Range(sched)`
ghost relation toSchedule (c : client) := Clients c ∧ (∃ r, unsatOf c r) ∧ ¬ inSched c

-- `Init`
after_init {
  unsatMap := requestEmpty
  alloc C R := false
  sched := (TSeq.empty : clientSeq)
}

-- `\E c \in Clients, S \in SUBSET Resources : Request(c, S)`
action Request (c : client) {
  require Clients c
  require ∀ r, ¬ unsatOf c r
  require ∀ r, ¬ alloc c r
  let s : resourceSet :| (∃ r, FinSet.mem r s) ∧ (∀ r, FinSet.mem r s → Resources r)
  unsatMap := requestUpdate unsatMap c s
}

-- `\E c \in Clients, S \in SUBSET Resources : Allocate(c, S)`; the inner
-- `\E i \in DOMAIN sched` is the choice `i` (source 1-based index).
action Allocate (c : client) {
  require Clients c
  let s : resourceSet :|
    (∃ r, FinSet.mem r s) ∧ (∀ r, FinSet.mem r s → Resources r ∧ available r ∧ unsatOf c r)
  let i : Int :| 1 ≤ i ∧ i ≤ TSeq.len sched ∧ TSeq.nth sched i = c ∧
    (∀ j : Int, 1 ≤ j → j < i → ∀ r, ¬ (ReadUnsat (TSeq.nth sched j) r ∧ FinSet.mem r s))
  if s = requestRow unsatMap c then
    sched := seqDrop sched i
  alloc c R := alloc c R ∨ FinSet.mem R s
  unsatMap := requestUpdate unsatMap c (rowDiff (requestRow unsatMap c) s)
}

-- `\E c \in Clients, S \in SUBSET Resources : Return(c, S)`
action Return (c : client) {
  require Clients c
  let s : resourceSet :| (∃ r, FinSet.mem r s) ∧ (∀ r, FinSet.mem r s → Resources r ∧ alloc c r)
  alloc c R := alloc c R ∧ ¬ FinSet.mem R s
}

-- `Schedule`. `PermSeqs(T)` for a finite `T` is the set of sequences that
-- list every element of `T` exactly once: length `n`, injective on
-- `1 .. Len(sq)`, with range `T`.
action Schedule {
  require ∃ c, toSchedule c
  -- PermSeqs(T) is exactly the finite, duplicate-free sequences with range T.
  let sq : clientSeq :|
    (∀ i j : Int, 1 ≤ i → i ≤ TSeq.len sq → 1 ≤ j → j ≤ TSeq.len sq →
      TSeq.nth sq i = TSeq.nth sq j → i = j) ∧
    (∀ c, toSchedule c ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧ TSeq.nth sq i = c)
  sched := TSeq.concat sched sq
}

-- `ResourceMutex == \A c1,c2 \in Clients : c1 # c2 => alloc[c1] \cap alloc[c2] = {}`
safety [ResourceMutex]
  ∀ c1 c2 : client, Clients c1 → Clients c2 → c1 ≠ c2 → ∀ r : resource, ¬ (alloc c1 r ∧ alloc c2 r)

-- The build's draft invariant
-- Supporting clauses for version 0 (SchedulingAllocator).
-- ResourceMutex should be inductive on its own: Allocate only hands out
-- `available` resources (held by no client in `Clients`), Return only
-- removes, Request/Schedule do not touch `alloc`.

-- Only clients hold resources (Allocate requires `Clients c`).
invariant [alloc_clients] ∀ C R, alloc C R → Clients C

-- Only resources are held (Allocate picks `s ⊆ Resources`).
invariant [alloc_resources] ∀ C R, alloc C R → Resources R

-- Outstanding requests name only resources (Request picks `s ⊆ Resources`,
-- Allocate only shrinks a row).
invariant [unsat_resources] ∀ C R, unsatOf C R → Resources R

-- A client never holds a resource it still requests (Request needs
-- `alloc c = {}`, Allocate removes what it grants from the row).
invariant [unsat_not_alloc] ∀ C R, unsatOf C R → ¬ alloc C R
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/scheduling-allocator-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end SchedulingAllocator
