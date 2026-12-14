import VeilRefinement.Frontend

/-! Translation of `AtomicBakery/AtomicBakeryWithoutSMTModel.tla`
    and the `MutualExclusion` property of
    `AtomicBakery/AtomicBakeryWithoutSMTDefs.tla` (theorem `Safety` in
    `AtomicBakery/AtomicBakeryWithoutSMT.tla`).

    `CONSTANT P` with `ASSUME P \subseteq Nat` becomes the immutable predicate
    `inP : Nat → Bool`; process ids are compared with `>`, so they stay `Nat`.
    Veil action parameters must range over finitely enumerable types, so each
    `p<k>(self)` disjunct of `\E self \in P : p(self)` becomes a parameterless
    action that chooses `self` with `let self :| inP self ∧ pc self = …`. -/
veil module AtomicBakeryAtomicBakeryWithoutSMTConcrete

-- The PlusCal labels of process `p` (`p7` is the critical section).
enum pcT = {PcP1, PcP2, PcP3, PcP4, PcP5, PcP6, PcP7, PcP8, PcDone}

-- `CONSTANT P`, `ASSUME PsubsetNat == P \subseteq Nat` (a sort fact).
immutable relation inP : Nat → Bool

function num : Nat → Nat
relation flag : Nat → Bool
function pc : Nat → pcT
-- `unread : P -> SUBSET P`
relation unread : Nat → Nat → Bool
-- `max`, renamed to avoid Lean's `max`.
function maxOf : Nat → Nat
function nxt : Nat → Nat

#gen_state

after_init {
  num I := 0
  flag I := false
  -- `unread \in [P -> SUBSET P]`, `max \in [P -> Nat]`, `nxt \in [P -> P]`
  unread S I := *
  maxOf S := *
  nxt S := *
  assume ∀ s i, (inP s ∧ unread s i) → inP i
  assume ∀ s, inP s → inP (nxt s)
  pc S := PcP1
}

action p1 {
  let self :| inP self ∧ pc self = PcP1
  unread self I := decide (inP I ∧ I ≠ self)
  maxOf self := 0
  flag self := true
  pc self := PcP2
}

action p2 {
  let self :| inP self ∧ pc self = PcP2
  if i :| unread self i then
    unread self i := false
    if num i > maxOf self then
      maxOf self := num i
    pc self := PcP2
  else
    pc self := PcP3
}

action p3 {
  let self :| inP self ∧ pc self = PcP3
  num self := maxOf self + 1
  pc self := PcP4
}

action p4 {
  let self :| inP self ∧ pc self = PcP4
  flag self := false
  unread self I := decide (inP I ∧ I ≠ self)
  pc self := PcP5
}

-- `\E i \in unread[self] : nxt' = [nxt EXCEPT ![self] = i]` followed by the
-- guard `~ flag[nxt'[self]]`.
action p5 {
  let self :| inP self ∧ pc self = PcP5
  if i :| unread self i then
    nxt self := i
    require ¬ flag (nxt self)
    pc self := PcP6
  else
    pc self := PcP7
}

action p6 {
  let self :| inP self ∧ pc self = PcP6
  require num (nxt self) = 0 ∨
          (if self > nxt self then num (nxt self) > num self
           else num (nxt self) ≥ num self)
  unread self (nxt self) := false
  pc self := PcP5
}

action p7 {
  let self :| inP self ∧ pc self = PcP7
  pc self := PcP8
}

action p8 {
  let self :| inP self ∧ pc self = PcP8
  num self := 0
  pc self := PcP1
}

-- `MutualExclusion == \A i,j \in P : (i # j) => ~ (pc[i] = "p7" /\ pc[j] = "p7")`
safety [MutualExclusion]
  ∀ i j, (inP i ∧ inP j) → i ≠ j → ¬ (pc i = PcP7 ∧ pc j = PcP7)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end AtomicBakeryAtomicBakeryWithoutSMTConcrete
