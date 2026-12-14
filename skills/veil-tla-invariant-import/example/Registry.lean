import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSetOfTSet

veil module Registry

type ids
type journalSeq
instantiate idsOps : TLA.FinSet Bool ids
instantiate journalOps : TLA.TSeq Bool journalSeq

individual registered : ids
individual journal : journalSeq
individual lastPosition : Int

#gen_state

theory ghost relation seen (s : journalSeq) (x : Bool) :=
  (1 ≤ TLA.TSeq.len s ∧ TLA.TSeq.nth s 1 = x) ∨
  (2 ≤ TLA.TSeq.len s ∧ TLA.TSeq.nth s 2 = x)

theory ghost function position (s : journalSeq) (x : Bool) : Int :=
  if 1 ≤ TLA.TSeq.len s && TLA.TSeq.nth s 1 == x then 1 else 2

after_init {
  registered := TLA.FinSet.empty
  journal := TLA.TSeq.empty
  lastPosition := 0
}

action Register (x : Bool) {
  require !TLA.FinSet.mem x registered
  registered := TLA.FinSet.insert x registered
  journal := TLA.TSeq.append journal x
  lastPosition := TLA.TSeq.len journal
}

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end Registry
