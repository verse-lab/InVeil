import VeilRefinement.Frontend

/-! Translation of `Paxos/ConsensusModel.tla` and the `Inv` of
    `Paxos/ConsensusDefs.tla` (the theorem `Spec => []Inv` of
    `Paxos/Consensus.tla`).

    `chosen` is a relation over the `values` sort. `Cardinality(chosen) <= 1`
    is stated as "`chosen` has at most one element", which is its meaning on
    every finite set; `FiniteSets`' `Cardinality` is unspecified on infinite
    sets. -/
veil module PaxosConsensusConcrete

-- CONSTANTS Values
type value

-- VARIABLES chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Values : chosen' = {v}
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

-- Inv == Cardinality(chosen) <= 1
safety [Inv] chosen V1 ∧ chosen V2 → V1 = V2

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PaxosConsensusConcrete
