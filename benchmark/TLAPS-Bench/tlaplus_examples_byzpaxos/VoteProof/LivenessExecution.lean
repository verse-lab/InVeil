import VeilRefinement.Frontend

-- Executable fixture with ballot 0, two acceptors, and their single joint quorum.
veil module VoteLivenessFinite

enum acceptor = {A0, A1}
enum value = {V0, V1}

relation promised : acceptor → Bool
relation voted : acceptor → value → Bool

#gen_state

after_init {
  promised A := false
  voted A V := false
}

action IncreaseMaxBal (a : acceptor) {
  require ¬ promised a
  promised a := true
}

action VoteFor (a : acceptor) (v : value) {
  require ∀ w, ¬ voted a w
  require ∀ p, p ≠ a → ∀ w, voted p w → w = v
  voted a v := true
  promised a := true
}

action stutter { pure () }

ghost relation chosen (v : value) := ∀ a, voted a v

-- The unique quorum contains both acceptors. Ballot 0 has no higher ballot.
temporal [Liveness]
  (∀ a : acceptor, 𝒲ℱ (IncreaseMaxBal a ∨ VoteFor a ·)) →
  (⌜ ∀ v, ¬ chosen v ⌝ ∧
    (∀ v : value, □ (⌜ chosen v ⌝ → □ ⌜ chosen v ⌝)) ∧
    □ ⌜ ∀ v w, chosen v → chosen w → v = w ⌝ ∧
    ◇ ⌜ ∃ v, chosen v ⌝)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end VoteLivenessFinite
