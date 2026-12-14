import Veil

/-! Translation of `Consensus_LivenessTheorem.tla`. -/

veil module PaxosConsensusLiveness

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

ghost relation noneChosen := ∀ v, ¬ chosen v

-- Next == /\ chosen = {}
--         /\ \E v \in Value : chosen' = {v}
action Choose (v : value) {
  require noneChosen
  chosen V := V = v
}

action stutter { pure () }

ghost relation someChosen := ∃ v, chosen v

-- The unindexed Choose is the union over all choices of v, just as TLA+ Next is.
temporal [LivenessTheorem] 𝒲ℱ Choose → ◇ ⌜ someChosen ⌝

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK

end PaxosConsensusLiveness
