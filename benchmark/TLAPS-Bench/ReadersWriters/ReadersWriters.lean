import VeilRefinement.Frontend
import VeilRefinement.TLA

/-! Source ReadersWriters_proof.tla
and ReadersWriters_proof/ReadersWriters.tla. waiting is an opaque extensional
finite function, whose entries encode <<"read",actor>> as (true,actor) and
<<"write",actor>> as (false,actor). Arithmetic is unbounded Int. -/
veil module ReadersWriters

type actor

@[veil_decl] structure Waiter (actor : Type) where
  reads : Bool
  who : actor

type waitSeq
instantiate qs : TLA.TSeq (Waiter actor) waitSeq
open TLA

immutable individual NumActors : Int
immutable function actorNumber : actor → Int
immutable function queued : waitSeq → Waiter actor → Bool

relation readers : actor → Bool
relation writers : actor → Bool
individual waiting : waitSeq

#gen_state
prove_on_instantiation { waitSeq := List (Waiter actor) }

assumption [NumActorsIsNat] 0 ≤ NumActors
assumption [actorNumberRange] ∀ a, 1 ≤ actorNumber a ∧ actorNumber a ≤ NumActors
assumption [actorNumberInjective] ∀ a b, actorNumber a = actorNumber b → a = b
assumption [actorNumberOnto] ∀ i : Int, 1 ≤ i → i ≤ NumActors → ∃ a, actorNumber a = i
assumption [queued_spec] ∀ s item, queued s item ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = item

assumption [seq_length_nonneg] ∀ (s : waitSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : waitSeq) = 0
assumption [seq_extensional] ∀ (s t : waitSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ (s : waitSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : waitSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : waitSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [seq_tail_length] ∀ (s : waitSeq), 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [seq_tail_entry] ∀ (s : waitSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)

ghost relation WaitingToRead (a : actor) := queued waiting (Waiter.mk true a)
ghost relation WaitingToWrite (a : actor) := queued waiting (Waiter.mk false a)

after_init {
  readers A := false
  writers A := false
  waiting := TSeq.empty
}

action TryRead {
  let a : actor :| ¬ WaitingToRead a
  waiting := TSeq.append waiting (Waiter.mk true a)
}

action TryWrite {
  let a : actor :| ¬ WaitingToWrite a
  waiting := TSeq.append waiting (Waiter.mk false a)
}

action ReadOrWrite {
  require waiting ≠ TSeq.empty
  require ∀ a, ¬ writers a
  let waiter := TSeq.nth waiting (1 : Int)
  if waiter.reads then
    readers waiter.who := true
    waiting := TSeq.tail waiting
  else
    require ∀ a, ¬ readers a
    writers waiter.who := true
    waiting := TSeq.tail waiting
}

action Stop {
  let a : actor :| readers a ∨ writers a
  if readers a then
    readers a := false
  else
    writers a := false
}

safety [Safety]
  ¬ ((∃ a, readers a) ∧ (∃ a, writers a)) ∧
  (∀ a b, writers a ∧ writers b → a = b)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module
end ReadersWriters
