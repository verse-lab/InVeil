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

/-! Translation of `Consensus/ConsensusModel.tla` and the `Inv`
    of `Consensus/ConsensusDefs.tla` (theorem `Invariance` of
    `Consensus/Consensus.tla`).

    `isValue` marks the members of the source set `Value`.
    `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` (with the
    `CardinalityAxiom` of `Consensus/Consensus/Sets.tla`) holds exactly when
    `chosen` has at most one element. -/

veil module ConsensusConsensus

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

-- Inv == /\ chosen \subseteq Value
--        /\ IsFiniteSet(chosen)
--        /\ Cardinality(chosen) \leq 1
safety [Inv]
  (∀ v : value, chosen v → isValue v) ∧
  (∀ v w : value, chosen v ∧ chosen w → v = w)

-- The build's draft invariant
-- Draft invariant for version 0 (the target ConsensusConsensusConcrete).
-- The safety clause Inv (chosen ⊆ Value ∧ |chosen| ≤ 1) is in the model itself.
-- Supporting clauses: each is one conjunct of Inv, or a restatement of one,
-- stated separately so that a failing goal names the fact it is about.

-- Only values are ever chosen: Choose requires isValue v and sets chosen to {v}.
invariant [chosen_is_value] ∀ v : value, chosen v → isValue v

-- At most one value is chosen: Choose fires only when nothing is chosen, and
-- chooses exactly one value.
invariant [chosen_at_most_one] ∀ v w : value, chosen v → chosen w → v = w

-- Once a value is chosen, every other value is not chosen (the contrapositive
-- form of chosen_at_most_one, as the Choose guard `∀ w, ¬ chosen w` reads it).
invariant [chosen_excludes_others] ∀ v w : value, chosen v → v ≠ w → ¬ chosen w
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/consensus-consensus-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ConsensusConsensus
