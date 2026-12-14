import VeilRefinement.Frontend

/-! Translation of `Consensus/ConsensusModel.tla` and the `Inv`
    of `Consensus/ConsensusDefs.tla` (theorem `Invariance` of
    `Consensus/Consensus.tla`).

    `isValue` marks the members of the source set `Value`.
    `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` (with the
    `CardinalityAxiom` of `Consensus/Consensus/Sets.tla`) holds exactly when
    `chosen` has at most one element. -/
veil module ConsensusConsensusConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end ConsensusConsensusConcrete
