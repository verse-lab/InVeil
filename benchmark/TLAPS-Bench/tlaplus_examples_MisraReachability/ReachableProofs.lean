import VeilRefinement.Frontend

/-! Translation of `ReachableProofs/Reachable.tla` (the
    PlusCal model) and `ReachableProofs/Reachability.tla` (`ExistsPath`,
    `ReachableFrom`), re-exported by `ReachableProofsDefs.tla`, and the
    theorem `Spec => []((pc = "Done") => (marked = Reachable))` of
    `ReachableProofs.tla`.

    A natural-valued rank witnesses that every reachable nonroot node has
    a finite path from Root. The rank is immutable and has no effect on
    the transitions. See ReachabilityEncoding.lean for exactness. -/

veil module MisraReachableConcrete

type node
-- PlusCal labels; `pc = "a"` and `pc = "Done"`.
enum pcT = {PcA, PcDone}

-- CONSTANTS Nodes, Succ, Root; Succ \in [Nodes -> SUBSET Nodes] and
-- Root \in Nodes hold by sort.
immutable relation succ : node → node → Bool
immutable individual root : node
immutable relation reachable : node → Bool
immutable function distance : node → Nat

relation marked : node → Bool
relation vroot : node → Bool
individual pc : pcT

#gen_state

assumption [root_reachable] reachable root
assumption [reachability_closed] ∀ x y, reachable x → succ x y → reachable y
assumption [reachable_from_predecessor]
  ∀ y, reachable y → y ≠ root →
    ∃ x, reachable x ∧ succ x y ∧ distance x < distance y

after_init {
  marked N := false
  vroot N := N = root
  pc := PcA
}

-- Label `a`, `vroot /= {}` branch, with `\E v \in vroot`.
action aStep (v : node) {
  require pc = PcA
  require vroot v
  if ¬ marked v then
    marked v := true
    vroot N := vroot N ∨ succ v N
  else
    vroot v := false
  pc := PcA
}

-- Label `a`, `vroot = {}` branch.
action aDone {
  require pc = PcA
  require ∀ v, ¬ vroot v
  pc := PcDone
}

-- (pc = "Done") => (marked = Reachable), with
-- Reachable == {n \in Nodes : \E m \in {Root} : ExistsPath(m, n)}
safety [DoneMarkedReachable]
  pc = PcDone → ∀ n, (marked n ↔ reachable n)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end MisraReachableConcrete
