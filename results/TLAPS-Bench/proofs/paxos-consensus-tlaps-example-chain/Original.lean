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

/-! Translation of `Paxos/ConsensusModel.tla` and the `Inv` of
    `Paxos/ConsensusDefs.tla` (the theorem `Spec => []Inv` of
    `Paxos/Consensus.tla`).

    `chosen` is a relation over the `values` sort. `Cardinality(chosen) <= 1`
    is stated as "`chosen` has at most one element", which is its meaning on
    every finite set; `FiniteSets`' `Cardinality` is unspecified on infinite
    sets. -/

veil module PaxosConsensus

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- CONSTANTS Values
type value

-- VARIABLES chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Values : chosen' = {v}
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

-- Inv == Cardinality(chosen) <= 1
safety [Inv] chosen V1 ∧ chosen V2 → V1 = V2

-- The build's draft invariant
-- Supporting clauses for version 0 (the target). Every reachable state has
-- `chosen` empty (after init) or the singleton {v} (after one Choose v, which
-- requires `chosen` empty, so it fires at most once). Each clause below is a
-- restatement of that fact and is inductive on its own.

-- Two chosen values are equal (curried form of Inv).
invariant [chosen_at_most_one] chosen V1 → chosen V2 → V1 = V2

-- A chosen value is the only chosen value.
invariant [chosen_singleton] chosen V1 → (chosen V2 ↔ V2 = V1)

-- No value other than a chosen one is chosen.
invariant [chosen_others_not] chosen V1 ∧ V1 ≠ V2 → ¬ chosen V2
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-consensus-tlaps-example-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PaxosConsensus
