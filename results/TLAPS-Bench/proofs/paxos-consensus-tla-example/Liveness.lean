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

/-! Translation of `ConsensusModel.tla`
    and the `Inv` of `ConsensusDefs.tla` (theorem
    `Invariance` of `Consensus.tla`).

    `chosen \subseteq Value` is a relation over the `value` sort.
    `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` holds exactly when
    `chosen` has at most one element. -/
veil module TlaplusPaxosConsensus

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
-- CONSTANT Value
type value

-- VARIABLE chosen
relation chosen : value → Bool

#gen_state

-- ASSUME ValuesNonempty == Value # {}
assumption [ValuesNonempty] ∃ v : value, v = v

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Value : chosen' = {v}
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

-- Inv == /\ TypeOK
--        /\ Cardinality(chosen) \leq 1
-- TypeOK == /\ chosen \subseteq Value      (sort fact)
--           /\ IsFiniteSet(chosen)
safety [Inv] chosen V1 ∧ chosen V2 → V1 = V2

action stutter { pure () }

ghost relation someChosen := ∃ v, chosen v

-- Choose is the source's existential Next, with each step changing chosen.
temporal [LivenessTheorem] 𝒲ℱ Choose → ◇ ⌜ someChosen ⌝

-- Baseline clauses for TlaplusPaxosConsensus.
--
-- The model's own safety clause `Inv` (chosen V1 ∧ chosen V2 → V1 = V2) is
-- inductive by itself:
--   * after_init sets every `chosen V` to false;
--   * `Choose v` sets `chosen V := V = v`, so any two chosen values equal `v`;
--   * `stutter` changes nothing.
-- No strengthening clause is needed, so this file declares none.
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [LivenessTheorem]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    -- From any state where nothing is chosen, weak fairness of Choose reaches a chosen value
    thave hProgress : ⌜ ¬ someChosen ⌝ ↝ ⌜ someChosen ⌝ by
      tclear hInit hInv
      trevert hNext hFair
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      -- 1. a step from "nothing chosen" leaves nothing chosen or chooses a value
      · tmonotone
        unveil_temporal
        grind
      -- 2. a Choose step from "nothing chosen" chooses its parameter
      · tmonotone
        unveil_temporal
        simp_all
      -- 3. Choose is enabled while nothing is chosen (the value sort is inhabited)
      · tmonotone
        unveil_temporal
        grind
    -- The run starts with nothing chosen
    thave hStart : ⌜ ¬ someChosen ⌝ by
      tclear * - hInit
      unveil_temporal
      grind
    tunfold Lentil.leads_to at hProgress
    treplace hProgress := Lentil.always_weaken hProgress
    tapply hProgress hStart

end TlaplusPaxosConsensus
