import VeilRefinement.Frontend

/-! Source SimpleAllocator_proof.tla.
Set predicates retain empty source domains; integer finite-set witnesses impose
no test bound. Scheduling sequences are opaque extensional finite functions. -/
veil module SimpleAllocator

type client
type resource
immutable relation Clients : client → Bool
immutable relation Resources : resource → Bool

-- Witnesses of `IsFiniteSet(Resources)` (see the assumptions below).
immutable individual numResources : Int
immutable function resourceIdx : resource → Int

relation unsatOf : client → resource → Bool
relation alloc : client → resource → Bool

#gen_state

-- `ASSUME IsFiniteSet(Resources)`: `resourceIdx` injects `Resources` into
-- `0 .. numResources-1`. A set is finite iff such an injection exists, and
-- `numResources`/`resourceIdx` are universally quantified theory constants,
-- so these two assumptions are `IsFiniteSet(Resources)` with its
-- existentials Skolemized.
assumption [resources_finite_range] ∀ r : resource, Resources r → 0 ≤ resourceIdx r ∧ resourceIdx r < numResources
assumption [resources_finite_injective]
  ∀ r1 r2 : resource, Resources r1 → Resources r2 → resourceIdx r1 = resourceIdx r2 → r1 = r2

-- `available == Resources \ (UNION {alloc[c] : c \in Clients})`
ghost relation available (r : resource) := Resources r ∧ ∀ c : client, Clients c → ¬ alloc c r

-- `Init`
after_init {
  unsatOf C R := false
  alloc C R := false
}

-- `\E c \in Clients, S \in SUBSET Resources : Request(c, S)`
action Request (c : client) {
  require Clients c
  require ∀ r, ¬ unsatOf c r
  require ∀ r, ¬ alloc c r
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resources r)
  unsatOf c R := s R
}

-- `\E c \in Clients, S \in SUBSET Resources : Allocate(c, S)`
action Allocate (c : client) {
  require Clients c
  let s : (resource → Bool) :|
    (∃ r, s r) ∧ (∀ r, s r → Resources r ∧ available r ∧ unsatOf c r)
  alloc c R := alloc c R ∨ s R
  unsatOf c R := unsatOf c R ∧ ¬ s R
}

-- `\E c \in Clients, S \in SUBSET Resources : Return(c, S)`
action Return (c : client) {
  require Clients c
  let s : (resource → Bool) :| (∃ r, s r) ∧ (∀ r, s r → Resources r ∧ alloc c r)
  alloc c R := alloc c R ∧ ¬ s R
}

-- `ResourceMutex == \A c1,c2 \in Clients : c1 # c2 => alloc[c1] \cap alloc[c2] = {}`
safety [ResourceMutex]
  ∀ c1 c2 : client, Clients c1 → Clients c2 → c1 ≠ c2 → ∀ r : resource, ¬ (alloc c1 r ∧ alloc c2 r)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SimpleAllocator
