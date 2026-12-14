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

/-! Translation of stages_proof/stages.tla (with
    stages_proofDefs.tla and stages_proof.tla).
    Target: `TypeCorrect == Spec => []TypeOK`. Fairness (`WF_vars`) is
    dropped; `cleanInstance` is unused by the target. -/

veil module GlowingRaccoonStages

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

enum teeT = {Hot, TooHot, Warm}
enum stageT = {StInit, StReady, StAnnealed, StExtended, StDenatured}

-- CONSTANTS DNA, PRIMER; ASSUME ConstantsAreNat == DNA \in Nat /\ PRIMER \in Nat
immutable individual DNA : Int
immutable individual PRIMER : Int

individual tee : teeT
-- `Int`, not `Nat`: the `\in Nat` conjuncts of TypeOK must stay violable.
individual primer : Int
individual dna : Int
individual template : Int
individual hybrid : Int
individual stage : stageT
individual cycle : Int

#gen_state

assumption [ConstantsAreNat] DNA ≥ 0 ∧ PRIMER ≥ 0

after_init {
  tee := Hot
  primer := PRIMER
  dna := DNA
  template := (0 : Int)
  hybrid := (0 : Int)
  stage := StInit
  cycle := (0 : Int)
}

action heat {
  require tee = Hot
  require stage = StInit ∨ stage = StExtended
  tee := TooHot
  -- Veil assignments are sequential: `template'` reads the pre-state
  -- `dna` and `hybrid`, so it is assigned before they are reset.
  primer := primer + hybrid
  template := template + hybrid + (2 : Int) * dna
  dna := (0 : Int)
  hybrid := (0 : Int)
  stage := StDenatured
}

action cool {
  require tee = TooHot
  require stage = StDenatured
  tee := Hot
  stage := StReady
}

-- \E k \in 1..natMin(primer, template), natMin(i,j) == IF i < j THEN i ELSE j
-- (`k` is chosen with `let :|`: Veil action labels cannot carry an `Int`.)
action anneal {
  require tee = Hot
  let limit := if primer < template then primer else template
  require limit ≥ 1
  let k : Int :| 1 ≤ k ∧ k ≤ limit
  require stage = StReady
  tee := Warm
  primer := primer - k
  template := template - k
  hybrid := hybrid + k
  stage := StAnnealed
}

action extend {
  require tee = Warm
  require stage = StAnnealed
  tee := Hot
  dna := dna + hybrid
  hybrid := (0 : Int)
  stage := StExtended
  cycle := cycle + (1 : Int)
}

-- TypeOK: `tee` and `stage` memberships are enum sort facts; the five
-- `\in Nat` conjuncts remain.
safety [TypeOK]
  primer ≥ 0 ∧ dna ≥ 0 ∧ template ≥ 0 ∧ hybrid ≥ 0 ∧ cycle ≥ 0

-- The build's draft invariant
-- Draft supporting clauses for version 0 (the target).
-- The target's safety clause TypeOK (primer, dna, template, hybrid, cycle ≥ 0)
-- is inductive on its own: every action adds nonnegative amounts or subtracts
-- k ≤ min(primer, template). These clauses record the stage/tee phase discipline.

-- heat is the only action entering StDenatured, and the only one setting TooHot.
invariant [tee_TooHot_iff_denatured] tee = TooHot ↔ stage = StDenatured
-- anneal is the only action entering StAnnealed, and the only one setting Warm.
invariant [tee_Warm_iff_annealed] tee = Warm ↔ stage = StAnnealed
-- heat resets dna and hybrid on entering StDenatured.
invariant [denatured_dna_hybrid_zero] stage = StDenatured → dna = (0 : Int) ∧ hybrid = (0 : Int)
-- cool keeps dna and hybrid from StDenatured.
invariant [ready_dna_hybrid_zero] stage = StReady → dna = (0 : Int) ∧ hybrid = (0 : Int)
-- anneal keeps dna from StReady.
invariant [annealed_dna_zero] stage = StAnnealed → dna = (0 : Int)
-- extend resets hybrid on entering StExtended.
invariant [extended_hybrid_zero] stage = StExtended → hybrid = (0 : Int)
-- StInit holds only in the initial state.
invariant [init_zero] stage = StInit → template = (0 : Int) ∧ hybrid = (0 : Int) ∧ cycle = (0 : Int)
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/pcr-workflows-stages-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end GlowingRaccoonStages
