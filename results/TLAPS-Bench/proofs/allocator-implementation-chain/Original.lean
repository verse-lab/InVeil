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

/-! Translation of `AllocatorImplementation_proof/AllocatorImplementation.tla`
    (`Specification`, with `Sched == INSTANCE SchedulingAllocator` from
    `AllocatorImplementation_proof/SchedulingAllocator.tla`) and `ASSUME
    ClientsFinite` from `AllocatorImplementation_proofDefs.tla`.

    The source TypeCorrect obligation is represented by TypeInvariant.

    * `Clients` and `Resources` are predicates on the carrier sorts; `unsat`, `alloc`, `requests`,
      `holding : Clients -> SUBSET Resources` are relations (`unsat` is a
      token of Veil's grammar and is renamed `unsatOf`).
    * `sched : Seq(Clients)` is `schedLen` plus `schedAt` (0-based).
    * A message `[type |-> t, clt |-> c, rsrc |-> S]` must be storable in
      `network`, so the value `S \in SUBSET Resources` is an element of the
      sort `rset` with membership `memR`; `rset_extensional` makes two
      elements with the same members the same message, as in TLA+.
      `network \subseteq Messages` is the relation `network t c S`. -/

veil module AllocatorImplementation

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type client
type resource
type rset
type requestMap

immutable relation Clients : client → Bool
immutable relation Resources : resource → Bool

enum msgT = {MRequest, MAllocate, MReturn}

-- Witnesses of `IsFiniteSet(Resources)` and `ClientsFinite` (see the
-- assumptions below).
immutable individual numResources : Nat
immutable function resourceIdx : resource → Nat
immutable individual numClients : Nat
immutable function clientIdx : client → Nat

immutable relation memR : resource → rset → Bool
immutable relation outsideUnsat : requestMap → client → resource → Bool
immutable function outsideAlloc : (client → resource → Bool) → client → resource → Bool

immutable individual requestEmpty : requestMap
immutable relation requestMem : requestMap → client → resource → Bool
immutable function requestUpdate : requestMap → client → rset → requestMap
immutable function requestDifference : requestMap → client → rset → rset

individual unsatMap : requestMap
relation alloc : client → resource → Bool
individual schedLen : Nat
function schedAt : Nat → client
relation requests : client → resource → Bool
relation holding : client → resource → Bool
relation network : msgT → client → rset → Bool

#gen_state

-- `ASSUME IsFiniteSet(Resources)` and `ASSUME ClientsFinite ==
-- IsFiniteSet(Clients)`: `resourceIdx`/`clientIdx` inject each sort into
-- `0 .. n-1`. A set is finite iff such an injection exists, and the
-- witnesses are universally quantified theory constants, so these
-- assumptions are the two `IsFiniteSet`s with their existentials
-- Skolemized.
assumption [resources_finite_range] ∀ r : resource, Resources r → resourceIdx r < numResources
assumption [resources_finite_injective]
  ∀ r1 r2 : resource, Resources r1 ∧ Resources r2 ∧ resourceIdx r1 = resourceIdx r2 → r1 = r2
assumption [clients_finite_range] ∀ c : client, Clients c → clientIdx c < numClients
assumption [clients_finite_injective]
  ∀ c1 c2 : client, Clients c1 ∧ Clients c2 ∧ clientIdx c1 = clientIdx c2 → c1 = c2
-- Sets are equal iff they have the same members.
assumption [rset_extensional]
  ∀ S1 S2 : rset, (∀ r : resource, memR r S1 ↔ memR r S2) → S1 = S2

assumption [rsetComplete] ∀ choose : resource → Bool, ∃ s : rset,
  ∀ r, memR r s = choose r

assumption [requestEmptySpec] ∀ c r, ¬ requestMem requestEmpty c r
assumption [requestPadding] ∀ m c r, ¬ Clients c → ¬ requestMem m c r
assumption [requestUpdateSpec] ∀ m c s row r,
  requestMem (requestUpdate m c s) row r =
    if Clients c ∧ row = c then memR r s else requestMem m row r
assumption [requestDifferenceSpec] ∀ m c s r,
  memR r (requestDifference m c s) ↔ requestMem m c r ∧ ¬ memR r s
assumption [requestExtensional] ∀ m m',
  (∀ c r, requestMem m c r = requestMem m' c r) → m = m'

-- `Sched!available`
ghost relation unsatOf (c : client) (r : resource) := requestMem unsatMap c r

ghost relation available (r : resource) := Resources r ∧ (∀ c : client, Clients c → ¬ alloc c r)
ghost relation validResources (s : rset) := ∀ r, memR r s → Resources r
ghost relation readUnsat (c : client) (r : resource) :=
  if Clients c then unsatOf c r else outsideUnsat unsatMap c r
ghost relation readAlloc (c : client) (r : resource) :=
  if Clients c then alloc c r else outsideAlloc alloc c r
ghost relation inSched (c : client) := ∃ k : Nat, k < schedLen ∧ schedAt k = c
-- `Sched!toSchedule`
ghost relation toSchedule (c : client) := Clients c ∧ (∃ r, unsatOf c r) ∧ ¬ inSched c

-- `Init`
after_init {
  unsatMap := requestEmpty
  alloc C R := false
  schedLen := 0
  requests C R := false
  holding C R := false
  network T C S := false
}

-- `\E c \in Clients, S \in SUBSET Resources : Request(c, S)`
action Request (c : client) (s : rset) {
  require Clients c ∧ validResources s
  require ∀ r, ¬ requests c r
  require ∀ r, ¬ holding c r
  require ∃ r, memR r s
  requests c R := memR R s
  network MRequest c s := true
}

-- `\E m \in network : RReq(m)`, `m = [type |-> "request", clt |-> c, rsrc |-> s]`
action RReq (c : client) (s : rset) {
  require network MRequest c s
  require ∀ r, ¬ readAlloc c r
  if Clients c then
    unsatMap := requestUpdate unsatMap c s
  network MRequest c s := false
}

-- `\E c \in Clients, S \in SUBSET Resources : Allocate(c, S)`
action Allocate (c : client) (s : rset) {
  require Clients c ∧ validResources s
  -- `Sched!Allocate(c, s)`
  require ∃ r, memR r s
  require ∀ r, memR r s → available r ∧ unsatOf c r
  let i : Nat :| i < schedLen ∧ schedAt i = c ∧
    (∀ j : Nat, j < i → ∀ r, ¬ (readUnsat (schedAt j) r ∧ memR r s))
  if ∀ r, memR r s ↔ unsatOf c r then
    schedAt K := if K < i then schedAt K else schedAt (K + 1)
    schedLen := schedLen - 1
  alloc c R := alloc c R ∨ memR R s
  unsatMap := requestUpdate unsatMap c (requestDifference unsatMap c s)
  network MAllocate c s := true
}

-- `\E m \in network : RAlloc(m)`
action RAlloc (c : client) (s : rset) {
  require network MAllocate c s
  if Clients c then
    holding c R := holding c R ∨ memR R s
    requests c R := requests c R ∧ ¬ memR R s
  network MAllocate c s := false
}

-- `\E c \in Clients, S \in SUBSET Resources : Return(c, S)`
action Return (c : client) (s : rset) {
  require Clients c ∧ validResources s
  require ∃ r, memR r s
  require ∀ r, memR r s → holding c r
  holding c R := holding c R ∧ ¬ memR R s
  network MReturn c s := true
}

-- `\E m \in network : RRet(m)`
action RRet (c : client) (s : rset) {
  require network MReturn c s
  if Clients c then
    alloc c R := alloc c R ∧ ¬ memR R s
  network MReturn c s := false
}

-- `Schedule == Sched!Schedule /\ UNCHANGED <<requests,holding,network>>`
action Schedule {
  require ∃ c, toSchedule c
  let n : Nat :| True
  let sq : (Nat → client) :|
    (∀ k1 k2 : Nat, k1 < n ∧ k2 < n ∧ sq k1 = sq k2 → k1 = k2) ∧
    (∀ c, toSchedule c ↔ ∃ k : Nat, k < n ∧ sq k = c)
  schedAt K := if K < schedLen then schedAt K else sq (K - schedLen)
  schedLen := schedLen + n
}

safety [TypeInvariant]
  (∀ c r, unsatOf c r ∨ alloc c r ∨ requests c r ∨ holding c r → Clients c ∧ Resources r) ∧
  (∀ i : Nat, i < schedLen → Clients (schedAt i)) ∧
  (∀ t c s, network t c s → Clients c ∧ validResources s)

-- The head (v0 = the target) needs no supporting clause: the safety clause
-- TypeInvariant is inductive on its own. The build's per-field split of it
-- (unsat_typed, alloc_typed, requests_typed, holding_typed, sched_typed,
-- network_typed) only added goals, two of them untranslatable for SMT
-- (RReq/unsat_typed, Allocate/unsat_typed); see chain/notes.md.
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/allocator-implementation-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end AllocatorImplementation
