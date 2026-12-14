-- Rows have exactly the three participants of the recorded TLC instance.
-- Their cells retain unbounded integer fields.
abbrev Cell (valueType : Type) := Int × Int × Option valueType
abbrev Row (valueType : Type) := Cell valueType × Cell valueType × Cell valueType
abbrev Participants := Fin 8
abbrev Msg (valueType : Type) := Fin 3 × Participants × Row valueType

private def participantMem (p : Fin 3) (s : Participants) : Bool :=
  s.val.testBit p.val

private def participantSetOf (pred : Fin 3 → Bool) : Participants :=
  ⟨(if pred 0 then 1 else 0) + (if pred 1 then 2 else 0) + (if pred 2 then 4 else 0), by
    split <;> split <;> split <;> decide⟩

private def participantMembers (s : Participants) : List (Fin 3) :=
  (List.finRange 3).filter (fun p => participantMem p s)

instance : TLA.FinSet (Fin 3) Participants where
  mem := participantMem
  empty := 0
  insert p s := participantSetOf (fun q => q == p || participantMem q s)
  remove p s := participantSetOf (fun q => q != p && participantMem q s)
  inter s t := participantSetOf (fun p => participantMem p s && participantMem p t)
  union s t := participantSetOf (fun p => participantMem p s || participantMem p t)
  diff s t := participantSetOf (fun p => participantMem p s && !participantMem p t)
  card s := (participantMembers s).length

instance [Ord valueType] [Std.TransOrd valueType] [Std.LawfulEqOrd valueType]
    [DecidableEq valueType] : TLA.FinSet (Msg valueType) (OrdList (Msg valueType)) :=
  TLA.FinSet.ofLawfulTSet

instance [Ord valueType] [Std.TransOrd valueType] [Std.LawfulEqOrd valueType]
    [DecidableEq valueType] : TLA.FinSetMembers (Msg valueType) (OrdList (Msg valueType)) :=
  TLA.FinSetMembers.ofLawfulTSet

abbrev configuredSorts (valueType ballotType : Type) [Ord valueType] : Instantiation where
  participant := Fin 3
  value := valueType
  ballot := ballotType
  participantSet := Participants
  stateRow := Row valueType
  message := Msg valueType
  messageSet := OrdList (Msg valueType)
  voteValue := Option valueType

private def atParticipant (r : Row v) (p : Fin 3) : Cell v :=
  if p = 0 then r.1 else if p = 1 then r.2.1 else r.2.2

private def replaceParticipant (r : Row v) (p : Fin 3) (c : Cell v) : Row v :=
  if p = 0 then (c, r.2) else if p = 1 then (r.1, c, r.2.2) else (r.1, r.2.1, c)

private theorem participantCases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 :=
  (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p

private theorem cell_ext {a b : Cell v}
    (h : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2) : a = b :=
  Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

private theorem read_replace (r : Row v) (p q : Fin 3) (c : Cell v) :
    atParticipant (replaceParticipant r p c) q = if q = p then c else atParticipant r q := by
  rcases participantCases p with rfl | rfl | rfl <;>
    rcases participantCases q with rfl | rfl | rfl <;> rfl

abbrev ConfiguredTheory :=
  Theory (Fin 3) (Fin 2) (Fin 4) Participants (Row (Fin 2)) (Msg (Fin 2))
    (OrdList (Msg (Fin 2))) (Option (Fin 2))

def configuredTheory : ConfiguredTheory where
  ballotNumber b := b.val
  NP := 3
  PIndex p := (p.val : Int) + 1
  setIndex s p := ((participantMembers s).idxOf p : Int)
  others p := participantSetOf (· != p)
  singleton p := participantSetOf (· == p)
  noVote := none
  someVote := some
  rowBal r p := (atParticipant r p).1
  rowVBal r p := (atParticipant r p).2.1
  rowVVal r p := (atParticipant r p).2.2
  rowSeed := ((-1, -1, none), (-1, -1, none), (-1, -1, none))
  rowUpdate r p b vb vv := replaceParticipant r p (b, vb, vv)
  mFrom m := m.1
  mTo m := m.2.1
  mState m := m.2.2
  makeMessage p s r := (p, s, r)
  acceptedBallot s b := (TSet.toList s).any fun m =>
    let c := atParticipant m.2.2 m.1
    c.1 == b && c.2.1 == b
  hasVote s a b v := (TSet.toList s).any fun m =>
    let c := atParticipant m.2.2 a
    m.1 == a && c.1 == b && c.2.1 == b && c.2.2 == v

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 3) (Fin 2) (Fin 4) Participants
      (Row (Fin 2)) (Msg (Fin 2)) (OrdList (Msg (Fin 2))) (Option (Fin 2))
      configuredTheory := by
  let law : TLA.LawfulFinSet (Msg (Fin 2)) (OrdList (Msg (Fin 2))) :=
    TLA.FinSet.ofLawfulTSet_lawful
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    (fun _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ _ _ => rfl), ?_,
    law.ext, law.mem_empty, (fun S m n => law.mem_insert m n S), ?_, ?_, by decide⟩
  · intro i hi hmax
    refine ⟨⟨(i - 1).toNat, by change i ≤ 3 at hmax; omega⟩, ?_⟩
    change ((i - 1).toNat : Int) + 1 = i
    omega
  · intro S i hi hmax
    have hcard : FinSet.card S ≤ 3 := (by decide : ∀ s : Participants, FinSet.card s ≤ 3) S
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> revert S <;> decide
  · intro r s h
    exact Prod.ext (cell_ext (h 0)) (Prod.ext (cell_ext (h 1)) (cell_ext (h 2)))
  · intro p
    rcases participantCases p with rfl | rfl | rfl <;> decide
  · intro r p b vb vv q
    change (atParticipant (replaceParticipant r p (b, vb, vv)) q).1 =
      (if q = p then b else (atParticipant r q).1) ∧
      (atParticipant (replaceParticipant r p (b, vb, vv)) q).2.1 =
      (if q = p then vb else (atParticipant r q).2.1) ∧
      (atParticipant (replaceParticipant r p (b, vb, vv)) q).2.2 =
      (if q = p then vv else (atParticipant r q).2.2)
    rw [read_replace]
    split <;> simp_all
  · exact fun _ _ hfrom hto hstate => Prod.ext hfrom (Prod.ext hto hstate)
  · intro s b
    simp [List.any_eq_true, TSet.toList_contains_iff, FinSet.mem]
  · intro s a b v
    simp [List.any_eq_true, TSet.toList_contains_iff, FinSet.mem, and_assoc]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 3) (Fin 2) (Fin 4) Participants
      (Row (Fin 2)) (Msg (Fin 2)) (OrdList (Msg (Fin 2))) (Option (Fin 2))
      configuredTheory) := ⟨configuredAssumptions⟩
