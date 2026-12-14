import VeilRefinement.Frontend

/-! Finite counterpart for the two-client, two-resource validation instance.
`false` and `true` enumerate each domain. The first and second entries of a
resource row correspond to those resources. A request map stores one row per
client in the same order. -/
veil module SchedulingAllocator

abbrev client := Bool
abbrev resource := Bool
abbrev resourceSet := Bool × Bool
abbrev requests := resourceSet × resourceSet
abbrev clientSeq := List client

individual unsatMap : requests
relation alloc : client → resource → Bool
individual sched : clientSeq

#gen_state

private def rowMem (s : resourceSet) (r : resource) : Bool :=
  if r then s.2 else s.1

private def rowDiff (s t : resourceSet) : resourceSet :=
  (s.1 && !t.1, s.2 && !t.2)

private def requestRow (m : requests) (c : client) : resourceSet :=
  if c then m.2 else m.1

private def requestUpdate (m : requests) (c : client) (s : resourceSet) : requests :=
  if c then (m.1, s) else (s, m.2)

private def scheduleIndex (i : Bool) : Nat :=
  if i then 1 else 0

private def scheduledAt (s : clientSeq) (i : Bool) : Option client :=
  s[scheduleIndex i]?

ghost relation unsatOf (c : client) (r : resource) := rowMem (requestRow unsatMap c) r

ghost relation available (r : resource) := ∀ c : client, ¬ alloc c r

ghost relation toSchedule (c : client) :=
  (∃ r : resource, unsatOf c r) ∧ ¬ sched.contains c

after_init {
  unsatMap := ((false, false), (false, false))
  alloc C R := false
  sched := []
}

action Request (c : client) {
  require ∀ r : resource, ¬ unsatOf c r ∧ ¬ alloc c r
  let s : resourceSet :| ∃ r : resource, rowMem s r
  unsatMap := requestUpdate unsatMap c s
}

action Allocate (c : client) {
  let s : resourceSet :|
    (∃ r : resource, rowMem s r) ∧
    (∀ r : resource, rowMem s r → available r ∧ unsatOf c r)
  -- At most two distinct clients can appear in a reachable schedule.
  let i : Bool :| scheduledAt sched i = some c ∧
    (∀ j : Bool, scheduleIndex j < scheduleIndex i →
      ∀ d : client, scheduledAt sched j = some d →
        ∀ r : resource, ¬ (unsatOf d r ∧ rowMem s r))
  if s = requestRow unsatMap c then
    sched := sched.eraseIdx (scheduleIndex i)
  alloc c R := alloc c R ∨ rowMem s R
  unsatMap := requestUpdate unsatMap c (rowDiff (requestRow unsatMap c) s)
}

action Return (c : client) {
  let s : resourceSet :|
    (∃ r : resource, rowMem s r) ∧ (∀ r : resource, rowMem s r → alloc c r)
  alloc c R := alloc c R ∧ ¬ rowMem s R
}

action Schedule {
  require ∃ c : client, toSchedule c
  let reverse : Bool :| True
  let first := if reverse then true else false
  let second := !first
  let pending := if toSchedule first then [first] else []
  let pending := if toSchedule second then pending ++ [second] else pending
  sched := sched ++ pending
}

safety [ResourceMutex]
  ∀ c d : client, c ≠ d → ∀ r : resource, ¬ (alloc c r ∧ alloc d r)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SchedulingAllocator
