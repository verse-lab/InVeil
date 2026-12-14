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

/-! Translation of `ConsensusModel.tla`
    and `ConsensusDefs.tla` (`TypeOK`, `Inv`).

    `chosen` is a relation over the `value` sort, so `chosen \subseteq Value`
    is a sort fact. `IsFiniteSet(chosen)` is *not* a sort fact for a relation,
    but `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` is equivalent to
    "`chosen` has at most one element", which is what the clause states. -/
veil module ByzpaxosConsensus

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type value

relation chosen : value → Bool

#gen_state

-- `ASSUME ValueNonempty == Value # {}` (also implied by `type`'s `Inhabited`).
assumption [ValueNonempty] ∃ v : value, v = v

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == chosen = {} /\ \E v \in Value : chosen' = {v}
-- (named `Choose`: Veil reserves `Next`)
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen U := if U = v then true else false
}

-- `Inv == TypeOK /\ Cardinality(chosen) \leq 1`, with
-- `TypeOK == chosen \subseteq Value /\ IsFiniteSet(chosen)`.
safety [Inv]
  chosen V1 ∧ chosen V2 → V1 = V2

-- [Next]_vars permits stuttering everywhere. Choose always changes chosen.
action stutter { pure () }

temporal [Liveness]
  (𝒲ℱ Choose) → ◇ ⌜ ∃ v, chosen v ⌝

-- The Veil trace already satisfies Spec, on both sides of the equivalence.
temporal [LiveSpecEquals]
  (𝒲ℱ Choose) ↔ (□ ◇ ⟨Choose⟩ ∨ □ ◇ ⌜ ∃ v, chosen v ⌝)

-- Baseline clauses for ByzpaxosConsensus.
--
-- No clause beyond the model's own safety clause `Inv` (at most one value
-- chosen) is needed: `Inv` is inductive by itself. `after_init` chooses
-- nothing; `Choose v` requires that nothing is chosen and sets
-- `chosen = {v}`; `stutter` changes nothing. (First check: all 3 goals
-- proven by SMT, no CTI.)
--
-- The temporal proofs in Liveness.lean use no helper invariant from
-- `hInv`: `Enabled Choose ↔ nothing chosen` is a one-state fact proven there
-- with `unveil_temporal` (witness: `value` is inhabited).
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/byzantine-paxos-consensus/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ByzpaxosConsensus
