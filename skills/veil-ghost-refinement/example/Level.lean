import Veil

veil module OrderedVotes

type node
type round
type quorum
instantiate tot : TotalOrder round
open TotalOrder

immutable relation member : node → quorum → Bool

individual cur : round
individual count : Int
relation voted : node → round → Bool

#gen_state

after_init {
  count := 0
  voted N R := false
}

action advance (r : round) {
  require le cur r
  cur := r
}

action vote (n : node) (q : quorum) {
  require member n q
  voted n cur := true
}

action raise {
  let b : Int :| count < b ∧ b ≤ count + 2
  count := b
}

safety [voted_upto_cur] voted N R → le R cur
safety [count_nonneg] 0 ≤ count
safety [below_count] ∀ k : Int, 0 ≤ k → k < count → k + 1 ≤ count

-- INVEIL_INVARIANTS

#gen_spec

-- INVEIL_CHECK

end OrderedVotes
