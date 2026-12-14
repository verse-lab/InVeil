import VeilRefinement.Frontend

/-! Translation of `ConsensusModel.tla`
    and the `Inv` of `ConsensusDefs.tla` (theorem
    `Invariance` of `Consensus.tla`).

    `chosen \subseteq Value` is a relation over the `value` sort.
    `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` holds exactly when
    `chosen` has at most one element. -/
veil module TlaplusPaxosConsensusConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TlaplusPaxosConsensusConcrete
