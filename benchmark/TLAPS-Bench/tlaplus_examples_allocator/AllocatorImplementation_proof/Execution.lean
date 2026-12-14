import VeilRefinement.Frontend

/-! Executable restriction of AllocatorImplementation for the two-client,
two-resource TLC fixture. Schedule enumerates every list of distinct clients.
The symbolic task retains its unbounded sequence representation. -/
veil module AllocatorImplementationFinite

enum client = {Client0, Client1}
enum resource = {Resource2, Resource3}
enum msgT = {MRequest, MAllocate, MReturn}
enum suffix = {NoClients, First, Second, FirstSecond, SecondFirst}
type rset
immutable relation memR : resource → rset → Bool
immutable function suffixList : suffix → List client

relation unsatOf : client → resource → Bool
relation alloc : client → resource → Bool
individual sched : List client
relation requests : client → resource → Bool
relation holding : client → resource → Bool
relation network : msgT → client → rset → Bool

#gen_state

ghost relation available (r : resource) := ∀ c : client, ¬ alloc c r
ghost relation toSchedule (c : client) :=
  (∃ r, unsatOf c r) ∧ c ∉ sched

after_init {
  unsatOf C R := false
  alloc C R := false
  sched := []
  requests C R := false
  holding C R := false
  network T C S := false
}

action Request (c : client) (s : rset) {
  require ∀ r, ¬ requests c r
  require ∀ r, ¬ holding c r
  require ∃ r, memR r s
  requests c R := memR R s
  network MRequest c s := true
}

action RReq (c : client) (s : rset) {
  require network MRequest c s
  require ∀ r, ¬ alloc c r
  unsatOf c R := memR R s
  network MRequest c s := false
}

action Allocate (c : client) (s : rset) {
  require ∃ r, memR r s
  require ∀ r, memR r s → available r ∧ unsatOf c r
  let before := sched.takeWhile (· != c)
  require c ∈ sched
  require ∀ other : client, other ∈ before → ∀ r, ¬ (unsatOf other r ∧ memR r s)
  if ∀ r, memR r s ↔ unsatOf c r then
    sched := sched.erase c
  alloc c R := alloc c R ∨ memR R s
  unsatOf c R := unsatOf c R ∧ ¬ memR R s
  network MAllocate c s := true
}

action RAlloc (c : client) (s : rset) {
  require network MAllocate c s
  holding c R := holding c R ∨ memR R s
  requests c R := requests c R ∧ ¬ memR R s
  network MAllocate c s := false
}

action Return (c : client) (s : rset) {
  require ∃ r, memR r s
  require ∀ r, memR r s → holding c r
  holding c R := holding c R ∧ ¬ memR R s
  network MReturn c s := true
}

action RRet (c : client) (s : rset) {
  require network MReturn c s
  alloc c R := alloc c R ∧ ¬ memR R s
  network MReturn c s := false
}

action Schedule {
  require ∃ c, toSchedule c
  let choice : suffix :| ∀ c : client, toSchedule c ↔ c ∈ suffixList choice
  sched := sched ++ suffixList choice
}

-- The finite carriers enforce TypeInvariant. Check uniqueness separately
-- because the schedule representation relies on it when removing a client.
safety [ScheduleHasNoDuplicates] sched.Nodup

-- INVEIL_INVARIANTS
#gen_spec

def configuredTheory : Theory client_IndT resource_IndT msgT_IndT suffix_IndT (Fin 4) where
  memR r s := s.val.testBit (if r = Resource2 then 0 else 1)
  suffixList
    | .NoClients => []
    | .First => [Client0]
    | .Second => [Client1]
    | .FirstSecond => [Client0, Client1]
    | .SecondFirst => [Client1, Client0]

-- INVEIL_CHECK
#register_module

end AllocatorImplementationFinite
