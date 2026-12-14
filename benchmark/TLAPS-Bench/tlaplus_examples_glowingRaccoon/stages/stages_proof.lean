import VeilRefinement.Frontend

/-! Translation of stages_proof/stages.tla (with
    stages_proofDefs.tla and stages_proof.tla).
    Target: `TypeCorrect == Spec => []TypeOK`. Fairness (`WF_vars`) is
    dropped; `cleanInstance` is unused by the target. -/
veil module GlowingRaccoonStagesConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end GlowingRaccoonStagesConcrete
