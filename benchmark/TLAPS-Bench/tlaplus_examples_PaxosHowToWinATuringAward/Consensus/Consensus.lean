import VeilRefinement.Frontend

/-! Translation of `ConsensusModel.tla` and the
    `Inv` of `.../ConsensusDefs.tla` (theorem `Invariance` of
    `.../Consensus.tla`).

    `isValue` marks the members of the source set `Value`.
    `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` holds exactly when
    `chosen` has at most one element. -/
veil module PaxosTuringConsensusConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PaxosTuringConsensusConcrete
