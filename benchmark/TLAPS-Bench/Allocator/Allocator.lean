import VeilRefinement.Frontend

veil module Allocator

type client
type resource
immutable relation Client : client → Bool
immutable relation Resource : resource → Bool

relation unsatOf : client → resource → Bool
relation alloc : client → resource → Bool

#gen_state

ghost relation available (r : resource) :=
  Resource r ∧ ∀ c : client, Client c → ¬ alloc c r

after_init {
  unsatOf C R := false
  alloc C R := false
}

action Request (c : client) {
  require Client c
  require ∀ r, ¬ unsatOf c r
  require ∀ r, ¬ alloc c r
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resource r)
  unsatOf c R := s R
}

action Allocate (c : client) {
  require Client c
  let s : (resource → Bool) :|
    (∃ r, s r) ∧ (∀ r, s r → available r ∧ unsatOf c r)
  alloc c R := alloc c R ∨ s R
  unsatOf c R := unsatOf c R ∧ ¬ s R
}

action Return (c : client) {
  require Client c
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resource r ∧ alloc c r)
  alloc c R := alloc c R ∧ ¬ s R
}

-- Membership outside Client × Resource is represented by false.
safety [TypeInvariant]
  ∀ c r, (unsatOf c r ∨ alloc c r) → Client c ∧ Resource r

safety [Mutex]
  ∀ c d r, Client c → Client d → Resource r → alloc c r → alloc d r → c = d

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module
end Allocator
