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

/-! Source SimpleAllocator_proof.tla.
Set predicates retain empty source domains; integer finite-set witnesses impose
no test bound. Scheduling sequences are opaque extensional finite functions. -/

veil module SimpleAllocator

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type client
type resource
immutable relation Clients : client → Bool
immutable relation Resources : resource → Bool

-- Witnesses of `IsFiniteSet(Resources)` (see the assumptions below).
immutable individual numResources : Int
immutable function resourceIdx : resource → Int

relation unsatOf : client → resource → Bool
relation alloc : client → resource → Bool

#gen_state

-- `ASSUME IsFiniteSet(Resources)`: `resourceIdx` injects `Resources` into
-- `0 .. numResources-1`. A set is finite iff such an injection exists, and
-- `numResources`/`resourceIdx` are universally quantified theory constants,
-- so these two assumptions are `IsFiniteSet(Resources)` with its
-- existentials Skolemized.
assumption [resources_finite_range] ∀ r : resource, Resources r → 0 ≤ resourceIdx r ∧ resourceIdx r < numResources
assumption [resources_finite_injective]
  ∀ r1 r2 : resource, Resources r1 → Resources r2 → resourceIdx r1 = resourceIdx r2 → r1 = r2

-- `available == Resources \ (UNION {alloc[c] : c \in Clients})`
ghost relation available (r : resource) := Resources r ∧ ∀ c : client, Clients c → ¬ alloc c r

-- `Init`
after_init {
  unsatOf C R := false
  alloc C R := false
}

-- `\E c \in Clients, S \in SUBSET Resources : Request(c, S)`
action Request (c : client) {
  require Clients c
  require ∀ r, ¬ unsatOf c r
  require ∀ r, ¬ alloc c r
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resources r)
  unsatOf c R := s R
}

-- `\E c \in Clients, S \in SUBSET Resources : Allocate(c, S)`
action Allocate (c : client) {
  require Clients c
  let s : (resource → Bool) :|
    (∃ r, s r) ∧ (∀ r, s r → Resources r ∧ available r ∧ unsatOf c r)
  alloc c R := alloc c R ∨ s R
  unsatOf c R := unsatOf c R ∧ ¬ s R
}

-- `\E c \in Clients, S \in SUBSET Resources : Return(c, S)`
action Return (c : client) {
  require Clients c
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resources r ∧ alloc c r)
  alloc c R := alloc c R ∧ ¬ s R
}

-- `ResourceMutex == \A c1,c2 \in Clients : c1 # c2 => alloc[c1] \cap alloc[c2] = {}`
safety [ResourceMutex]
  ∀ c1 c2 : client, Clients c1 → Clients c2 → c1 ≠ c2 → ∀ r : resource, ¬ (alloc c1 r ∧ alloc c2 r)

-- The build's draft invariant
-- Draft invariant for version 0 (the target). ResourceMutex is the target's
-- safety clause; it is preserved by itself (Allocate only takes `available`
-- resources, which no client in Clients holds; Return only removes; Request
-- does not touch alloc). The clauses below are supporting facts.

-- Allocate is the only writer of alloc and requires `Clients c`.
invariant [alloc_in_clients] ∀ C R, alloc C R → Clients C
-- Allocate only adds resources with `Resources r`.
invariant [alloc_in_resources] ∀ C R, alloc C R → Resources R
-- Request (the only setter of unsatOf) requires `Clients c`.
invariant [unsat_in_clients] ∀ C R, unsatOf C R → Clients C
-- Request only asks for resources with `Resources r`.
invariant [unsat_in_resources] ∀ C R, unsatOf C R → Resources R
-- A resource is never both requested-unsatisfied and allocated for one client:
-- Request requires alloc c empty; Allocate clears unsatOf on what it allocates.
invariant [unsat_alloc_disjoint] ∀ C R, ¬ (unsatOf C R ∧ alloc C R)
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/simple-allocator-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end SimpleAllocator
