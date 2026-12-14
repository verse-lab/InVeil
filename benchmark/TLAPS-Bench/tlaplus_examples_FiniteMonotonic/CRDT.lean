import VeilRefinement.Frontend

veil module CRDT

type node

immutable relation inNode : node → Bool
immutable individual numNodes : Nat
immutable function nodeIndex : node → Nat

function counter : node → node → Int

#gen_state

assumption [finiteNodeRange] ∀ n, inNode n → nodeIndex n < numNodes
assumption [finiteNodeInjection]
  ∀ n o, inNode n ∧ inNode o ∧ nodeIndex n = nodeIndex o → n = o

after_init {
  counter N O := 0
}

action Increment (n : node) {
  require inNode n
  counter n n := counter n n + 1
}

procedure gossipUpdate (n : node) (o : node) {
  counter o V := if inNode V then
    (if counter n V > counter o V then counter n V else counter o V)
    else counter o V
}

action Gossip (n : node) (o : node) {
  require inNode n ∧ inNode o
  gossipUpdate n o
}

ghost relation Agreeing :=
  ∀ n o v, inNode n → inNode o → inNode v → counter n v = counter o v

action GossipMove (n : node) (o : node) {
  require inNode n ∧ inNode o
  require ∃ v, inNode v ∧ counter n v > counter o v
  gossipUpdate n o
}

action stutter { pure () }

temporal (only := verify) [Monotonicity]
  ∀ n : node, ∀ o : node, ∀ previous : Int,
    □ (⌜ inNode n ∧ inNode o ∧ counter n o = previous ⌝ →
      ◯ ⌜ previous ≤ counter n o ⌝)

temporal (only := verify) [Convergence]
  ((∀ n : node, ∀ o : node, 𝒲ℱ (GossipMove n o)) ∧
    ◇ □ (⟨ Gossip ⟩ ∨ ⟨ stutter ⟩)) →
    □ ◇ ⌜ Agreeing ⌝

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end CRDT
