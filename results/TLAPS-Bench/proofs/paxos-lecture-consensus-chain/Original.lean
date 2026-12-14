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

/-! Translation of `ConsensusModel.tla` and the
    `Inv` of `.../ConsensusDefs.tla` (theorem `Invariance` of
    `.../Consensus.tla`).

    `isValue` marks the members of the source set `Value`.
    `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` holds exactly when
    `chosen` has at most one element. -/

veil module PaxosTuringConsensus

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- CONSTANT Value
type value
immutable relation isValue : value → Bool

-- VARIABLE chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Value : chosen' = {v}
action Choose (v : value) {
  require isValue v
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

-- Inv == /\ TypeOK
--        /\ Cardinality(chosen) \leq 1
-- TypeOK == /\ chosen \subseteq Value
--           /\ IsFiniteSet(chosen)
safety [Inv]
  (∀ v : value, chosen v → isValue v) ∧
  (∀ v w : value, chosen v ∧ chosen w → v = w)

-- The build's draft invariant
-- Supporting clauses for version 0 (the target). Each restates one conjunct of
-- the safety clause `Inv` as a single fact, so the sweep reports them apart.

-- Every chosen value is a member of `Value` (TypeOK's `chosen \subseteq Value`).
invariant [chosen_isValue] ∀ V, chosen V → isValue V

-- At most one value is chosen (Cardinality(chosen) ≤ 1).
invariant [chosen_unique] ∀ V1 V2, chosen V1 → chosen V2 → V1 = V2

-- The same fact, phrased as exclusion: a chosen value excludes every other.
invariant [chosen_excludes_other] ∀ V1 V2, chosen V1 → V1 ≠ V2 → ¬ chosen V2
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-lecture-consensus-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PaxosTuringConsensus
