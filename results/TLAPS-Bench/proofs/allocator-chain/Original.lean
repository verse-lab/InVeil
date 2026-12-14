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

veil module Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type client
type resource
immutable relation Client : client → Bool
immutable relation Resource : resource → Bool

relation unsatOf : client → resource → Bool
relation alloc : client → resource → Bool

#gen_state

ghost relation available (r : resource) :=
  Resource r ∧ ∀ c : client, Client c → ¬ alloc c r

after_init {
  unsatOf C R := false
  alloc C R := false
}

action Request (c : client) {
  require Client c
  require ∀ r, ¬ unsatOf c r
  require ∀ r, ¬ alloc c r
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resource r)
  unsatOf c R := s R
}

action Allocate (c : client) {
  require Client c
  let s : (resource → Bool) :|
    (∃ r, s r) ∧ (∀ r, s r → available r ∧ unsatOf c r)
  alloc c R := alloc c R ∨ s R
  unsatOf c R := unsatOf c R ∧ ¬ s R
}

action Return (c : client) {
  require Client c
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resource r ∧ alloc c r)
  alloc c R := alloc c R ∧ ¬ s R
}

-- Membership outside Client × Resource is represented by false.
safety [TypeInvariant]
  ∀ c r, (unsatOf c r ∨ alloc c r) → Client c ∧ Resource r

safety [Mutex]
  ∀ c d r, Client c → Client d → Resource r → alloc c r → alloc d r → c = d

-- The build's draft invariant
-- Draft invariant for Allocator v0 (supporting clauses beside the safety clauses
-- TypeInvariant and Mutex declared in the model).

-- Request picks s with s r → Resource r and guards Client c.
invariant [unsat_typed] ∀ c r, unsatOf c r → Client c ∧ Resource r

-- Allocate adds only r with available r (so Resource r) for a client with Client c.
invariant [alloc_typed] ∀ c r, alloc c r → Client c ∧ Resource r

-- Request requires ∀ r, ¬ alloc c r; Allocate removes from unsatOf what it adds to alloc.
invariant [unsat_not_alloc] ∀ c r, unsatOf c r → ¬ alloc c r

-- Mutex without the Client/Resource premises (follows from alloc_typed and Mutex).
invariant [alloc_exclusive] ∀ c d r, alloc c r → alloc d r → c = d
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/allocator-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Allocator
