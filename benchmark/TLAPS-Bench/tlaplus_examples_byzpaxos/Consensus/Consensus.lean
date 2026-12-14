import VeilRefinement.Frontend

/-! Translation of `ConsensusModel.tla`
    and `ConsensusDefs.tla` (`TypeOK`, `Inv`).

    `chosen` is a relation over the `value` sort, so `chosen \subseteq Value`
    is a sort fact. `IsFiniteSet(chosen)` is *not* a sort fact for a relation,
    but `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` is equivalent to
    "`chosen` has at most one element", which is what the clause states. -/
veil module ByzpaxosConsensusConcrete

type value

relation chosen : value → Bool

#gen_state

-- `ASSUME ValueNonempty == Value # {}` (also implied by `type`'s `Inhabited`).
assumption [ValueNonempty] ∃ v : value, v = v

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == chosen = {} /\ \E v \in Value : chosen' = {v}
-- (named `Choose`: Veil reserves `Next`)
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen U := if U = v then true else false
}

-- `Inv == TypeOK /\ Cardinality(chosen) \leq 1`, with
-- `TypeOK == chosen \subseteq Value /\ IsFiniteSet(chosen)`.
safety [Inv]
  chosen V1 ∧ chosen V2 → V1 = V2

-- [Next]_vars permits stuttering everywhere. Choose always changes chosen.
action stutter { pure () }

temporal [Liveness]
  (𝒲ℱ Choose) → ◇ ⌜ ∃ v, chosen v ⌝

-- The Veil trace already satisfies Spec, on both sides of the equivalence.
temporal [LiveSpecEquals]
  (𝒲ℱ Choose) ↔ (□ ◇ ⟨Choose⟩ ∨ □ ◇ ⌜ ∃ v, chosen v ⌝)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end ByzpaxosConsensusConcrete
