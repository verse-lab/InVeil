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

/-! Translation of clean_proof/clean.tla (with
    clean_proofDefs.tla and clean_proof.tla).
    Targets: `PrimerPositive == Spec => []primerPositive` and
    `Preservation == Spec => []preservationInvariant`. -/

veil module GlowingRaccoonClean

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

enum teeT = {Hot, TooHot, Warm}

-- CONSTANTS DNA, PRIMER; ASSUME ConstantsAreNat == DNA \in Nat /\ PRIMER \in Nat
immutable individual DNA : Int
immutable individual PRIMER : Int

individual tee : teeT
-- Naturals arithmetic is integer arithmetic on naturals; `Int` keeps
-- `primer >= 0` a real (violable) property and `primer - k` untruncated.
individual primer : Int
individual dna : Int
individual template : Int
individual hybrid : Int

#gen_state

assumption [ConstantsAreNat] DNA ≥ 0 ∧ PRIMER ≥ 0

after_init {
  tee := Hot
  primer := PRIMER
  dna := DNA
  template := (0 : Int)
  hybrid := (0 : Int)
}

action heat {
  require tee = Hot
  tee := TooHot
  -- Veil assignments are sequential: `template'` reads the pre-state
  -- `dna` and `hybrid`, so it is assigned before they are reset.
  primer := primer + hybrid
  template := template + hybrid + (2 : Int) * dna
  dna := (0 : Int)
  hybrid := (0 : Int)
}

action cool {
  require tee = TooHot
  tee := Hot
}

-- \E k \in 1..natMin(primer, template), natMin(i,j) == IF i < j THEN i ELSE j
-- (`k` is chosen with `let :|`: Veil action labels cannot carry an `Int`.)
action anneal {
  require tee = Hot
  let limit := if primer < template then primer else template
  require limit ≥ 1
  let k : Int :| 1 ≤ k ∧ k ≤ limit
  tee := Warm
  primer := primer - k
  template := template - k
  hybrid := hybrid + k
}

action extend {
  require tee = Warm
  tee := Hot
  dna := dna + hybrid
  hybrid := (0 : Int)
}

-- primerPositive == (primer >= 0)
safety [primerPositive]
  primer ≥ 0

-- preservationInvariant == template + primer + 2*(dna + hybrid) = PRIMER + 2 * DNA
safety [preservationInvariant]
  template + primer + 2 * (dna + hybrid) = PRIMER + 2 * DNA

-- The build's draft invariant
-- hybrid only grows by k ≥ 1 in anneal and is reset to 0 by heat/extend;
-- needed for primerPositive under heat (primer' = primer + hybrid).
invariant [hybridNonneg] hybrid ≥ (0 : Int)

-- dna starts at DNA ≥ 0, is reset to 0 by heat, and grows by hybrid ≥ 0 in extend.
invariant [dnaNonneg] dna ≥ (0 : Int)

-- template grows by hybrid + 2*dna ≥ 0 in heat and shrinks by k ≤ min(primer, template) in anneal.
invariant [templateNonneg] template ≥ (0 : Int)

-- hybrid is non-zero only between anneal (tee := Warm) and extend (tee := Hot, hybrid := 0).
invariant [hybridZeroUnlessWarm] tee ≠ Warm → hybrid = (0 : Int)
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/pcr-workflows-clean-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end GlowingRaccoonClean
