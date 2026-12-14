import VeilRefinement.Frontend

/-! Translation of clean_proof/clean.tla (with
    clean_proofDefs.tla and clean_proof.tla).
    Targets: `PrimerPositive == Spec => []primerPositive` and
    `Preservation == Spec => []preservationInvariant`. -/
veil module GlowingRaccoonCleanConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end GlowingRaccoonCleanConcrete
