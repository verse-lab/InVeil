import VeilRefinement.Frontend

/-! Parallel reachability from the ParReachProofs model. -/
veil module MisraParReachConcrete

type node
type worker
enum pcT = {PcA, PcB, PcC, PcDone}

immutable relation succ : node → node → Bool
immutable individual root : node
immutable relation reachable : node → Bool
immutable function distance : node → Nat

relation marked : node → Bool
relation vroot : node → Bool
function pc : worker → pcT
function u : worker → node
relation toVroot : worker → node → Bool

#gen_state

assumption [root_reachable] reachable root
assumption [reachability_closed] ∀ x y, reachable x → succ x y → reachable y
assumption [reachable_from_predecessor]
  ∀ y, reachable y → y ≠ root →
    ∃ x, reachable x ∧ succ x y ∧ distance x < distance y

after_init {
  marked N := false
  vroot N := N = root
  u P := root
  toVroot P N := false
  pc P := PcA
}

action aSelect (p : worker) (v : node) {
  require pc p = PcA
  require vroot v
  u p := v
  pc p := PcB
}

action aDone (p : worker) {
  require pc p = PcA
  require ∀ v, ¬ vroot v
  pc p := PcDone
}

action b (p : worker) {
  require pc p = PcB
  let v := u p
  if ¬ marked v then
    marked v := true
    toVroot p N := succ v N
    pc p := PcC
  else
    vroot v := false
    pc p := PcA
}

action cAdd (p : worker) (v : node) {
  require pc p = PcC
  require toVroot p v
  vroot v := true
  toVroot p v := false
}

action cDone (p : worker) {
  require pc p = PcC
  require ∀ v, ¬ toVroot p v
  pc p := PcA
}

action stutter { pure () }

ghost relation projectedRoot (n : node) := vroot n ∨ ∃ p : worker, toVroot p n
ghost relation projectedDone := ∀ p : worker, pc p = PcDone

ghost relation reachabilityStep (oldMarked oldRoot : node → Bool) (oldDone : Bool) :=
  ((∀ n, (marked n ↔ oldMarked n) ∧ (projectedRoot n ↔ oldRoot n)) ∧
    (projectedDone ↔ oldDone)) ∨
  (¬ oldDone ∧
    ((projectedDone ∧ (∀ n, ¬ oldRoot n ∧ ¬ projectedRoot n ∧ (marked n ↔ oldMarked n))) ∨
     (¬ projectedDone ∧ ∃ v : node, oldRoot v ∧
       ((¬ oldMarked v ∧ (∀ n, (marked n ↔ oldMarked n ∨ n = v) ∧
                               (projectedRoot n ↔ oldRoot n ∨ succ v n))) ∨
        (oldMarked v ∧ (∀ n, (marked n ↔ oldMarked n) ∧
                             (projectedRoot n ↔ oldRoot n ∧ n ≠ v)))))))

temporal (only := verify) [Refinement]
  (⌜ ∃ count : Nat, ∃ index : worker → Nat,
      (∀ p : worker, index p < count) ∧
      (∀ p q : worker, index p = index q → p = q) ⌝ ∧
  (∀ p : worker, 𝒲ℱ (aSelect p · ∨ aDone p ∨ b p ∨ cAdd p · ∨ cDone p))) →
  (⌜ ¬ projectedDone ∧ (∀ n : node, ¬ marked n ∧ (projectedRoot n ↔ n = root)) ⌝ ∧
  ∀ oldMarked : node → Bool, ∀ oldRoot : node → Bool, ∀ oldDone : Bool,
    □ (⌜ (∀ n : node, (marked n ↔ oldMarked n) ∧ (projectedRoot n ↔ oldRoot n)) ∧
         (projectedDone ↔ oldDone) ⌝ →
      ◯ ⌜ reachabilityStep oldMarked oldRoot oldDone ⌝))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end MisraParReachConcrete
